module

public import LinePackings.Geometry.Spherical.ProjectiveCubeCover
public import LinePackings.DimensionThree.Nine.CommonCore

/-! # Seven common core boxes and the compatible pairs of sites for two extra lines -/

@[expose] public section
namespace LinePackings.NineHoleCover
open ProjectiveCube ScaledIntervals RankThreeGram

def alignments : List ((Fin 7 × Fin 7) × FrameRelabel 9) := [
  ((0,1), ⟨⟨![0, 1, 2, 3, 4, 5, 6, 7, 8], ![0, 1, 2, 3, 4, 5, 6, 7, 8], by decide, by decide⟩,![false,false,false,false,false,false,false,true,true]⟩),
  ((1,0), ⟨⟨![0, 1, 2, 3, 4, 5, 6, 8, 7], ![0, 1, 2, 3, 4, 5, 6, 8, 7], by decide, by decide⟩,![false,false,false,false,false,false,false,true,true]⟩),
  ((2,3), ⟨⟨![0, 5, 4, 6, 2, 1, 3, 7, 8], ![0, 5, 4, 6, 2, 1, 3, 7, 8], by decide, by decide⟩,![false,true,true,false,true,true,false,true,false]⟩),
  ((3,2), ⟨⟨![0, 5, 4, 6, 2, 1, 3, 8, 7], ![0, 5, 4, 6, 2, 1, 3, 8, 7], by decide, by decide⟩,![false,true,true,false,true,true,false,true,false]⟩),
  ((4,2), ⟨⟨![1, 0, 6, 5, 4, 3, 2, 7, 8], ![1, 0, 6, 5, 4, 3, 2, 7, 8], by decide, by decide⟩,![false,false,true,false,false,false,true,true,true]⟩),
  ((2,4), ⟨⟨![1, 0, 6, 5, 4, 3, 2, 8, 7], ![1, 0, 6, 5, 4, 3, 2, 8, 7], by decide, by decide⟩,![false,false,true,false,false,false,true,true,true]⟩),
  ((1,5), ⟨⟨![1, 3, 4, 2, 6, 0, 5, 7, 8], ![5, 0, 3, 1, 2, 6, 4, 7, 8], by decide, by decide⟩,![false,true,true,true,false,true,false,true,false]⟩),
  ((5,1), ⟨⟨![1, 3, 4, 2, 6, 0, 5, 8, 7], ![5, 0, 3, 1, 2, 6, 4, 8, 7], by decide, by decide⟩,![false,true,true,true,false,true,false,true,false]⟩),
  ((6,3), ⟨⟨![2, 4, 5, 6, 0, 3, 1, 7, 8], ![4, 6, 0, 5, 1, 2, 3, 7, 8], by decide, by decide⟩,![false,true,true,false,true,false,true,true,false]⟩),
  ((3,6), ⟨⟨![2, 4, 5, 6, 0, 3, 1, 8, 7], ![4, 6, 0, 5, 1, 2, 3, 8, 7], by decide, by decide⟩,![false,true,true,false,true,false,true,true,false]⟩),
  ((0,4), ⟨⟨![3, 1, 5, 0, 6, 2, 4, 7, 8], ![3, 1, 5, 0, 6, 2, 4, 7, 8], by decide, by decide⟩,![false,true,false,false,true,false,true,false,false]⟩),
  ((4,0), ⟨⟨![3, 1, 5, 0, 6, 2, 4, 8, 7], ![3, 1, 5, 0, 6, 2, 4, 8, 7], by decide, by decide⟩,![false,true,false,false,true,false,true,false,false]⟩),
  ((5,6), ⟨⟨![3, 2, 6, 4, 5, 1, 0, 7, 8], ![6, 5, 1, 0, 3, 4, 2, 7, 8], by decide, by decide⟩,![false,true,false,true,true,false,false,true,false]⟩),
  ((6,5), ⟨⟨![3, 2, 6, 4, 5, 1, 0, 8, 7], ![6, 5, 1, 0, 3, 4, 2, 8, 7], by decide, by decide⟩,![false,true,false,true,true,false,false,true,false]⟩)]

def table : Table 7 7 where
  core := ![![(281474945710656,281475007710656),(-31000000,31000000),(-31000000,31000000)],
    ![(-188408774230639,-188408712230638),(209117897424406,209117959424409),(-31000000,31000000)],
    ![(-20709216193771,-20709154193770),(234941828970644,234941890970652),(153628138931184,153628200931199)],
    ![(-188408774230639,-188408712230638),(83849748018430,83849810018438),(191571163460617,191571225460660)],
    ![(20709154193770,20709216193771),(46533085740007,46533147740013),(276828365681633,276828427681677)],
    ![(188408712230638,188408774230639),(-83849810018438,-83849748018430),(191571163460620,191571225460664)],
    ![(-188408774230639,-188408712230638),(-141875657490634,-141875595490625),(-153628200931216,-153628138931171)]]
  sites := ![![(188385684800547,188431801660729),(141852568060538,141898684920720),(-153651228361285,-153605111501103)],
    ![(20686126763679,20732243623861),(272235463818982,272281580679164),(-68394026140272,-68347909280090)],
    ![(188385684800547,188431801660729),(197602139262133,197648256122315),(-68394026140274,-68347909280092)],
    ![(-20732243623862,-20686126763680),(-171824324576074,-171778207715892),(221976079211280,222022196071462)],
    ![(-20732243623862,-20686126763680),(234918801540557,234964918400739),(-153651228361289,-153605111501107)],
    ![(-113798477103879,-113752360243697),(-130405954188536,-130359837328354),(221976079211284,222022196071466)],
    ![(113752360243696,113798477103878),(255627986734326,255674103594508),(-30451001610825,-30404884750643)]]
  pairs := alignments.map Prod.fst
  limit := 188408743231174

theorem core_contains : ∀ (i : Fin 7) (k : Fin 3),
    (interval (table.core i k)).1 ≤ (NineCommonCore.window i k).1 ∧
    (NineCommonCore.window i k).2 ≤ (interval (table.core i k)).2 := by decide +kernel

theorem symmetric_pairs : ∀ p ∈ table.pairs, (p.2,p.1) ∈ table.pairs := by decide +kernel

def vec (pair : Fin 7 × Fin 7) (i : Fin 9) : Vec :=
  if h : i.val < 7 then table.core ⟨i.val,h⟩ else
    if i.val = 7 then table.sites pair.1 else table.sites pair.2

def patchGram (pair : Fin 7 × Fin 7) : GramCertificates.Box 9 :=
  ⟨(0,1),fun i j => if i = j then (1,1) else interval (dotBox (vec pair i) (vec pair j))⟩

theorem patches_checked : alignments.all (fun a => NineFrameCertificate.check a.2 false (patchGram a.1)) = true := by
  decide +kernel

end LinePackings.NineHoleCover
