$ErrorActionPreference='Stop'
$here=Split-Path -Parent $PSScriptRoot
$source=Join-Path $here '2311-双覆盖缩界-20261220'
$steps=Join-Path $here '2311-无迹三次式-20261220\Steps.cs'
Add-Type -Path $steps,(Join-Path $source 'FiberCount.cs'),(Join-Path $source 'Shorter.cs'),(Join-Path $PSScriptRoot 'Probe.cs') -CompilerOptions @('/checked+','/optimize+')
[ElevenSizes.FiberCount]::SampleColumns($source)
