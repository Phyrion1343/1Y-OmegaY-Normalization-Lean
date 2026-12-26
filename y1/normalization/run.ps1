# Run the proved normalizer on one or more words or check a browser export.
# PowerShell 7. Examples from the project root:
#   ./y1/normalization/run.ps1 '1,2,5' '1,3,5,8'
#   ./y1/normalization/run.ps1 -Prefix '1,3,4,3' -Copies 4 -Take 12
#   ./y1/normalization/run.ps1 -Route '1,2,5,7'
#   ./y1/normalization/run.ps1 -Record '1-Y标准化记录.json'
[CmdletBinding(DefaultParameterSetName='Words')]
param(
    [Parameter(ParameterSetName='Words', Position=0, ValueFromRemainingArguments=$true)]
    [string[]] $Words,
    [Parameter(ParameterSetName='Record', Mandatory=$true)]
    [string] $Record,
    [Parameter(ParameterSetName='Batch', Mandatory=$true)]
    [string] $Batch,
    [Parameter(ParameterSetName='Route', Mandatory=$true)]
    [string] $Route,
    [Parameter(ParameterSetName='Prefix', Mandatory=$true)]
    [string] $Prefix,
    [Parameter(ParameterSetName='Prefix', Mandatory=$true)]
    [string] $Copies,
    [Parameter(ParameterSetName='Prefix', Mandatory=$true)]
    [string] $Take,
    [switch] $Core,
    [string] $Lean = '',
    [string] $OutputDir = ''
)
$ErrorActionPreference = 'Stop'
$root = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '../..'))
$project = Join-Path $root 'formalization/Concrete'
$cliArgs = @()
if ($Core) { $cliArgs += '--core' }
switch ($PSCmdlet.ParameterSetName) {
    'Route' { $cliArgs += @('--route', $Route) }
    'Prefix' { $cliArgs += @('--prefix', $Copies, $Take, $Prefix) }
    'Batch' { $cliArgs += @('--batch', (Resolve-Path -LiteralPath $Batch).Path) }
    'Record' { $cliArgs += @('--record', (Resolve-Path -LiteralPath $Record).Path) }
    'Words' {
        if (-not $Words.Count) { throw "Supply a sequence such as '1,3,5,8', -Batch path, or -Record path." }
        if ($Words -match '^--') { throw 'Use the named parameters for options.' }
        $cliArgs += $Words
    }
}
if (-not (Test-Path -LiteralPath (Join-Path $project 'lake-manifest.json')) -and
    (Test-Path -LiteralPath (Join-Path $root 'lakefile.toml'))) {
    if (-not $Lean) { $Lean = 'lean' }
    Push-Location -LiteralPath $root
    try {
        & lake env $Lean -s 65536 --run 'y1/normalization/cli/Main.lean' @cliArgs
        if ($LASTEXITCODE -ne 0) { throw "Lean returned status $LASTEXITCODE." }
    } finally {
        Pop-Location
    }
    return
}
if (-not $Lean) {
    $Lean = Join-Path $root '.tools/lean-4.33.1-windows/bin/lean.exe'
    if (-not (Test-Path -LiteralPath $Lean)) { $Lean = 'lean' }
}
if (-not $OutputDir) {
    $OutputDir = Join-Path $root 'tmp/y1-normalization-check'
    if (-not (Test-Path (Join-Path $OutputDir 'cli/Record.olean'))) {
        $OutputDir = Join-Path $root 'tmp/y1-complete-check'
    }
}
if (-not (Test-Path -LiteralPath (Join-Path $OutputDir 'cli/Record.olean'))) {
    throw 'First run check-lean.ps1 -Target cli.Audit. Supply the same -OutputDir to both scripts.'
}
$deps = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $project 'lake-manifest.json') | ConvertFrom-Json
$paths = @((Resolve-Path -LiteralPath $OutputDir).Path, (Join-Path $project '.lake/build/lib/lean'))
foreach ($pkg in $deps.packages) {
    $path = Join-Path (Join-Path $project $pkg.dir) '.lake/build/lib/lean'
    $paths += [IO.Path]::GetFullPath($path)
}
$oldLeanPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    & $Lean -s 65536 --run (Join-Path $PSScriptRoot 'cli/Main.lean') @cliArgs
    if ($LASTEXITCODE -ne 0) { throw "Lean returned status $LASTEXITCODE." }
} finally {
    $env:LEAN_PATH = $oldLeanPath
}
