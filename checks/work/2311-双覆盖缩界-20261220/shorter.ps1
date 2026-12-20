param([long]$Cap=3175000000,[int]$Jobs=4,[ValidatePattern('^[A-Za-z0-9]+$')][string]$Label='s11')
$ErrorActionPreference='Stop'
$src=Join-Path (Split-Path $PSScriptRoot) '2311-无迹三次式-20261220'
Add-Type -Path (Join-Path $src 'Steps.cs'),(Join-Path $PSScriptRoot 'FiberCount.cs'),(Join-Path $PSScriptRoot 'Shorter.cs') -CompilerOptions "/optimize+"
[ElevenSizes.FiberCount]::Sweep($PSScriptRoot,(Join-Path $PSScriptRoot $Label),$Jobs,$Cap)

