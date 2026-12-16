import Jets12
import Spectral24
import SpectralSix
import XJetChoices
import DJetChoices
import OcticJetChoices
import GaussianBridgeJetChoices

/-! Conditional classification from single-column spectral input on
all the covers, with the residual fourth and sixth powers
separated. The literature statements and the modular criterion are
parameters of the theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace FC.Fibre

structure Residual : Prop where
  fourth : Project12.FourthSource
  octic : Octic.ChoiceSource
  xcover : X.ChoiceSource
  dcover : D.ChoiceSource
  gaussian : Gauss.ChoiceSource

theorem Residual.read (s : Residual) : Refined.Sources46 :=
  ⟨s.fourth.read,Octic.readChoice s.octic,X.readChoice s.xcover,
   D.readChoice s.dcover,Gauss.readChoice s.gaussian⟩

structure Spectra23 : Prop where
  high : Project24.Source 17
  low : Six.Source

theorem Spectra23.jets (s : Spectra23) : Jets23 := ⟨s.high.toJets,s.low.toJets⟩

theorem Spectra23.height (s : Spectra23) {a b c n : ℕ}
    (hn : 17≤n) (hp : Primitive (a^2) (b^3) (c^n)) :
    max (b^3) (c^n) < 2^(if n=17 then 258 else 221 : ℕ) ∧
    mx (a^2) (b^3) (c^n) < 2^(if n=17 then 259 else 222 : ℕ) :=
  s.jets.height hn hp

structure Spectra : Prop where
  wide : Project12.WideSource
  rest : Residual
  cubic : Spectra23

theorem mixed (s : Project12.WideSource) (t : Residual)
    {p q : ℕ} (hp : 4≤p) (hq : 6≤q) : Excludes 2 p q :=
  Cases.all_mixed s.outer t.read hp hq

end FC.Fibre
namespace FC

theorem from_jets (lit : Literature) (tr : Trace.FNS) (s : Fibre.Spectra) : Strong :=
  from_fibres lit tr s.wide.outer s.rest.read s.cubic.jets.outer

end FC
#check FC.Fibre.mixed
#check FC.Fibre.Spectra23.height
#check FC.from_jets
#print axioms FC.Fibre.Residual.read
#print axioms FC.Fibre.Spectra23.height
#print axioms FC.Fibre.mixed
#print axioms FC.from_jets
