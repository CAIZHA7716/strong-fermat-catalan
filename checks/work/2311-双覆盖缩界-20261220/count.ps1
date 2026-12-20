param([switch]$Baseline)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'FiberCount.cs') -CompilerOptions "/optimize+"
[ElevenSizes.FiberCount]::Run($PSScriptRoot,$Baseline.IsPresent)
