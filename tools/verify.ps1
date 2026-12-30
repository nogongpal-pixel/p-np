[CmdletBinding()]
param(
    [switch]$Full,
    [switch]$Kernel,
    [switch]$Fresh,
    [string]$Lean4Lean
)

$ErrorActionPreference = "Stop"
$pythonCommand = Get-Command -Name python.exe -CommandType Application -All -ErrorAction SilentlyContinue |
    Where-Object { $_.Source -notlike "*\WindowsApps\*" } |
    Select-Object -First 1
$msysPython = Join-Path -Path $env:SystemDrive -ChildPath "msys64\ucrt64\bin\python.exe"
if ($pythonCommand) {
    $pythonPath = $pythonCommand.Source
} elseif (Test-Path -LiteralPath $msysPython -PathType Leaf) {
    $pythonPath = $msysPython
} else {
    throw "Python 3.11+ is required. Use python -B tools/verify.py with a configured Python."
}
$arguments = @("-B", (Join-Path -Path $PSScriptRoot -ChildPath "verify.py"))
if ($Full) {
    $arguments += "--full"
}
& $pythonPath @arguments
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
if ($Kernel -or $Fresh -or $Lean4Lean) {
    $checks = @("-B", (Join-Path -Path $PSScriptRoot -ChildPath "kernel_check.py"), "--complete")
    if ($Fresh) { $checks += "--fresh" }
    if ($Lean4Lean) {
        $checks += @("--lean4lean", (Resolve-Path -LiteralPath $Lean4Lean).Path)
    }
    & $pythonPath @checks
}
exit $LASTEXITCODE
