module

public import LinePackings.Certificates.Geometry.Near30362.Part000
public import LinePackings.Certificates.Geometry.Near30362.Part001
public import LinePackings.Certificates.Geometry.Near30362.Part002
public import LinePackings.Certificates.Geometry.Near30362.Part003
public import LinePackings.Certificates.Geometry.Near30362.Part004
public import LinePackings.Certificates.Geometry.Near30362.Part005
public import LinePackings.Certificates.Geometry.Near30362.Part006
public import LinePackings.Certificates.Geometry.Near30362.Part007
public import LinePackings.Certificates.Geometry.Near30362.Part008
public import LinePackings.Certificates.Geometry.Near30362.Part009
public import LinePackings.Certificates.Geometry.Near30362.Part010
public import LinePackings.Certificates.Geometry.Near30362.Part011
public import LinePackings.Certificates.Geometry.Near30362.Part012
public import LinePackings.Certificates.Geometry.Near30362.Part013
public import LinePackings.Certificates.Geometry.Near30362.Part014
public import LinePackings.Certificates.Geometry.Near30362.Part015
public import LinePackings.Certificates.Geometry.Near30362.Part016
public import LinePackings.Certificates.Geometry.Near30362.Part017
public import LinePackings.Certificates.Geometry.Near30362.Part018
public import LinePackings.Certificates.Geometry.Near30362.Part019
public import LinePackings.Certificates.Geometry.Near30362.Part020
public import LinePackings.Certificates.Geometry.Near30362.Part021
public import LinePackings.Certificates.Geometry.Near30362.Part022
public import LinePackings.Certificates.Geometry.Near30362.Part023
public import LinePackings.Certificates.Geometry.Near30362.Part024
public import LinePackings.Certificates.Geometry.Near30362.Part025
public import LinePackings.Certificates.Geometry.Near30362.Part026
public import LinePackings.Certificates.Geometry.Near30362.Part027
public import LinePackings.Certificates.Geometry.Near30362.Part028
public import LinePackings.Certificates.Geometry.Near30362.Part029
public import LinePackings.Certificates.Geometry.Near30362.Part030
public import LinePackings.Certificates.Geometry.Near30362.Part031
public import LinePackings.Certificates.Geometry.Near30362.Part032
public import LinePackings.Certificates.Geometry.Near30362.Part033
public import LinePackings.Certificates.Geometry.Near30362.Part034
public import LinePackings.Certificates.Geometry.Near30362.Part035
public import LinePackings.Certificates.Geometry.Near30362.Part036
public import LinePackings.Certificates.Geometry.Near30362.Part037
public import LinePackings.Certificates.Geometry.Near30362.Part038
public import LinePackings.Certificates.Geometry.Near30362.Part039
public import LinePackings.Certificates.Geometry.Near30362.Part040
public import LinePackings.Certificates.Geometry.Near30362.Part041
public import LinePackings.Certificates.Geometry.Near30362.Part042
public import LinePackings.Certificates.Geometry.Near30362.Part043
public import LinePackings.Certificates.Geometry.Near30362.Part044
public import LinePackings.Certificates.Geometry.Near30362.Part045
public import LinePackings.Certificates.Geometry.Near30362.Part046
public import LinePackings.Certificates.Geometry.Near30362.Part047
public import LinePackings.Certificates.Geometry.Near30362.Part048
public import LinePackings.Certificates.Geometry.Near30362.Part049
public import LinePackings.Certificates.Geometry.Near30362.Part050
public import LinePackings.Certificates.Geometry.Near30362.Part051
public import LinePackings.Certificates.Geometry.Near30362.Part052
public import LinePackings.Certificates.Geometry.Near30362.Part053
public import LinePackings.Certificates.Geometry.Near30362.Part054
public import LinePackings.Certificates.Geometry.Near30362.Part055
public import LinePackings.Certificates.Geometry.Near30362.Part056
public import LinePackings.Certificates.Geometry.Near30362.Part057
public import LinePackings.Certificates.Geometry.Near30362.Part058
public import LinePackings.Certificates.Geometry.Near30362.Part059
public import LinePackings.Certificates.Geometry.Near30362.Part060
public import LinePackings.Certificates.Geometry.Near30362.Part061
public import LinePackings.Certificates.Geometry.Near30362.Part062
public import LinePackings.Certificates.Geometry.Near30362.Part063
public import LinePackings.Certificates.Geometry.Near30362.Part064
public import LinePackings.Certificates.Geometry.Near30362.Part065
public import LinePackings.Certificates.Geometry.Near30362.Part066
public import LinePackings.Certificates.Geometry.Near30362.Part067
public import LinePackings.Certificates.Geometry.Near30362.Part068
public import LinePackings.Certificates.Geometry.Near30362.Part069
public import LinePackings.Certificates.Geometry.Near30362.Part070
public import LinePackings.Certificates.Geometry.Near30362.Part071
public import LinePackings.Certificates.Geometry.Near30362.Part072
public import LinePackings.Certificates.Geometry.Near30362.Part073
public import LinePackings.Certificates.Geometry.Near30362.Part074
public import LinePackings.Certificates.Geometry.Near30362.Part075
public import LinePackings.Certificates.Geometry.Near30362.Part076
public import LinePackings.Certificates.Geometry.Near30362.Part077
public import LinePackings.Certificates.Geometry.Near30362.Part078
public import LinePackings.Certificates.Geometry.Near30362.Part079
public import LinePackings.Certificates.Geometry.Near30362.Part080
public import LinePackings.Certificates.Geometry.Near30362.Part081
public import LinePackings.Certificates.Geometry.Near30362.Part082
public import LinePackings.Certificates.Geometry.Near30362.Part083
public import LinePackings.Certificates.Geometry.Near30362.Part084
public import LinePackings.Certificates.Geometry.Near30362.Part085
public import LinePackings.Certificates.Geometry.Near30362.Part086
public import LinePackings.Certificates.Geometry.Near30362.Part087
public import LinePackings.Certificates.Geometry.Near30362.Part088
public import LinePackings.Certificates.Geometry.Near30362.Part089
public import LinePackings.Certificates.Geometry.Near30362.Part090
public import LinePackings.Certificates.Geometry.Near30362.Part091
public import LinePackings.Certificates.Geometry.Near30362.Part092
public import LinePackings.Certificates.Geometry.Near30362.Part093
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Near-candidate replay on the selected twelve-line packing at row 30362
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Near30362
open LinePackings.Certificates.Map Census.PackedDisk

open Census.PackedDiskBridge

theorem node4 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (203787883138514 : ℝ) ≤ DR * c) (high : DR * c ≤ (205231908752503 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26f05fe456f8a2366b76e1ea19)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1705252305052444814692681299863, 1951014329349218262946292370181, 2196776353645996244113555855518, 3479093487890003885244124833336] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node5 sound width low high hstate
  · exact node6 sound width low high hstate
  · exact node7 sound width low high hstate
  · exact node8 sound width low high hstate

theorem node9 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (203787883138514 : ℝ) ≤ DR * c) (high : DR * c ≤ (205231908752503 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x2a7a085a8f4fb26f05fe456f8a)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1724989960877672841460957099927, 1960883157261834532512883945320, 2196776353645996246304875850448, 3479093487890003885244124833336] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node10 sound width low high hstate
  · exact node11 sound width low high hstate
  · exact node12 sound width low high hstate
  · exact node13 sound width low high hstate

theorem node2 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (203787883138514 : ℝ) ≤ DR * c) (high : DR * c ≤ (205231908752503 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [2804774912451376086217917773719, 3085062504155925061541161986585, 3365350095860473829701584252810, 3479093487890004144719619749115] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node3 sound width low high hstate
  · exact node4 sound width low high hstate
  · exact node9 sound width low high hstate
  · exact node14 sound width low high hstate

theorem node17 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (205231908752503 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26ea5c27463f3239e73c323007)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(205231908752503, 205953921559498), (205953921559498, 206675934366493)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node18 sound width hlo hhi state
  · exact node19 sound width hlo hhi state

theorem node24 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (205953921559498 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x2a36448b697df26ea5c27463f3) 75 0x18ac759cd4c4c166656afd339d)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(205953921559498, 206314927962995), (206314927962995, 206675934366493)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node25 sound width hlo hhi state
  · exact node26 sound width hlo hhi state

theorem node22 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (205953921559498 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x2a36448b697df26ea5c27463f3)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1774691844246643166958832629655, 1954849506966569162657947792285, 2135007169686495157685318405196, 3479093487890003871528610784507] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node23 sound width low high hstate
  · exact node24 sound width low high hstate
  · exact node27 sound width low high hstate
  · exact node28 sound width low high hstate

theorem node20 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (205231908752503 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x2a36448b697df26ea5c27463f3)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(205231908752503, 205953921559498), (205953921559498, 206675934366493)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node21 sound width hlo hhi state
  · exact node22 sound width hlo hhi state

theorem node15 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (205231908752503 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [2822024267527412099731655276439, 3083201074483762803434708938759, 3344377881440113291901367772147, 3479093487890004140062852683743] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node16 sound width low high hstate
  · exact node17 sound width low high hstate
  · exact node20 sound width low high hstate
  · exact node29 sound width low high hstate

theorem node1 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (203787883138514 : ℝ) ≤ DR * c) (high : DR * c ≤ (206675934366493 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(203787883138514, 205231908752503), (205231908752503, 206675934366493)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node2 sound width hlo hhi state
  · exact node15 sound width hlo hhi state

theorem node35 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (207397947173488 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26e3ca02b7a3e23d65adb6af43)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1776312212528216488186297497495, 1936205701894571571909545327744, 2096099191260926650101704206933, 3479093487890003862889304086570] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node36 sound width low high hstate
  · exact node37 sound width low high hstate
  · exact node38 sound width low high hstate
  · exact node39 sound width low high hstate

theorem node33 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26e3ca02b7a3e23d65adb6af43)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(206675934366493, 207397947173488), (207397947173488, 208119959980483)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node34 sound width hlo hhi state
  · exact node35 sound width hlo hhi state

theorem node43 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (207397947173488 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e) 75 0x18a306f22b2d8168dfda589ed8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(206675934366493, 207036940769990), (207036940769990, 207397947173488)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node44 sound width hlo hhi state
  · exact node45 sound width hlo hhi state

theorem node41 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (207397947173488 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1786963601665775226489006241687, 1951930354107318903160247459544, 2116897106548867076661434299096, 3479093487890003867507368969945] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node42 sound width low high hstate
  · exact node43 sound width low high hstate
  · exact node46 sound width low high hstate
  · exact node47 sound width low high hstate

theorem node52 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (207758953576985 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e) 75 0x189414af9a24816b34cc246c66)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3166977569832977106778507147838, 3252787651046605664754472285343, 3323009657642705832146240237312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node53 sound width low high hstate
  · exact node54 sound width low high hstate
  · exact node55 sound width low high hstate

theorem node50 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (207397947173488 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e) 75 0x189414af9a24816b34cc246c66)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(207397947173488, 207758953576985), (207758953576985, 208119959980483)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node51 sound width hlo hhi state
  · exact node52 sound width hlo hhi state

theorem node48 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (207397947173488 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1798510187878791446651062237079, 1947304689569859056070868364390, 2096099191260926652566174540360, 3479093487890003862889304086570] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node49 sound width low high hstate
  · exact node50 sound width low high hstate
  · exact node56 sound width low high hstate
  · exact node57 sound width low high hstate

theorem node40 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29f1392a0453a26e3ca02b7a3e)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(206675934366493, 207397947173488), (207397947173488, 208119959980483)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node41 sound width hlo hhi state
  · exact node48 sound width hlo hhi state

theorem node31 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (208119959980483 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [2839325319595995514502483589015, 3081167488619348514156458716995, 3323009657642705794038909073982, 3479093487890004135318153872698] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node32 sound width low high hstate
  · exact node33 sound width low high hstate
  · exact node40 sound width low high hstate
  · exact node58 sound width low high hstate

theorem node65 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x26e06f22230d22415fbddbcc46) 75 0x1a30887972f18186f10c833843)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208480966383980), (208480966383980, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node66 sound width hlo hhi state
  · exact node67 sound width hlo hhi state

theorem node62 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26e06f22230d22415fbddbcc46)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1796745556058026010177994798999, 1935849024669233272798076420462, 2074952493280440520733643454531, 3479093487890003858193793888024] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node63 sound width low high hstate
  · exact node64 sound width low high hstate
  · exact node65 sound width low high hstate
  · exact node68 sound width low high hstate

theorem node75 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208300463182231 : ℝ) ≤ DR * c) (high : DR * c ≤ (208480966383980 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x27e8a9aa5f0a026e06f22230d2)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3121016571534443188457211834578, 3161903973353840138210253213881] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node76 sound width low high hstate
  · exact node77 sound width low high hstate

theorem node73 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208480966383980 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x27e8a9aa5f0a026e06f22230d2)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208300463182231), (208300463182231, 208480966383980)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node74 sound width hlo hhi state
  · exact node75 sound width hlo hhi state

theorem node72 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208480966383980 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3161903973353840129131426230482, 3243678776992634028637508989088, 3301240816204473266143398309998] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node73 sound width low high hstate
  · exact node78 sound width low high hstate
  · exact node79 sound width low high hstate

theorem node82 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208480966383980 : ℝ) ≤ DR * c) (high : DR * c ≤ (208661469585729 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x27dc89cfa973d26e06f22230d2)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1861645804913126531903206846797, 1901996367036944092609622803525, 1942346929160766154622366761163, 1942959816941714263605536357714] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node83 sound width low high hstate
  · exact node84 sound width low high hstate
  · exact node85 sound width low high hstate
  · exact node86 sound width low high hstate

theorem node87 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208661469585729 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x27dc89cfa973d26e06f22230d2)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1861429124758189895510804525389, 1902194470849949824377081469055, 1942959816941714254689899615320] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node88 sound width low high hstate
  · exact node89 sound width low high hstate
  · exact node90 sound width low high hstate

theorem node81 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208480966383980 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x27dc89cfa973d26e06f22230d2)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208480966383980, 208661469585729), (208661469585729, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node82 sound width hlo hhi state
  · exact node87 sound width hlo hhi state

theorem node91 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208480966383980 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d) 86 0x28d8a47d2fda927dc89cfa973d)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208480966383980, 208661469585729), (208661469585729, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node92 sound width hlo hhi state
  · exact node93 sound width hlo hhi state

theorem node80 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208480966383980 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3158151643709999841973656236242, 3236174117704957957088411817789, 3301240816204473264477029203369] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node81 sound width low high hstate
  · exact node91 sound width low high hstate
  · exact node94 sound width low high hstate

theorem node71 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x18860ab10903216db8ce89f14d)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208480966383980), (208480966383980, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node72 sound width hlo hhi state
  · exact node80 sound width hlo hhi state

theorem node96 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208480966383980 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x1a30887972f1818860ab109032)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208300463182231), (208300463182231, 208480966383980)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node97 sound width hlo hhi state
  · exact node98 sound width hlo hhi state

theorem node101 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208661469585729 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x1a30887972f1818860ab109032)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208661469585729, 208751721186603), (208751721186603, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node102 sound width hlo hhi state
  · exact node103 sound width hlo hhi state

theorem node99 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208480966383980 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x1a30887972f1818860ab109032)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208480966383980, 208661469585729), (208661469585729, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node100 sound width hlo hhi state
  · exact node101 sound width hlo hhi state

theorem node95 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2) 75 0x1a30887972f1818860ab109032)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208480966383980), (208480966383980, 208841972787478)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node96 sound width hlo hhi state
  · exact node99 sound width hlo hhi state

theorem node69 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29aae2668955e26e06f22230d2)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1810967140602992430732543309719, 1942959816941714234433363112269, 2074952493280440522312556515378, 3479093487890003858193793888024] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node70 sound width low high hstate
  · exact node71 sound width low high hstate
  · exact node95 sound width low high hstate
  · exact node104 sound width low high hstate

theorem node60 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (208841972787478 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [2859017523225618935197807720343, 3080129169715046198686349249606, 3301240816204473229828090376402, 3479093487890004130484500075870] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node61 sound width low high hstate
  · exact node62 sound width low high hstate
  · exact node69 sound width low high hstate
  · exact node105 sound width low high hstate

theorem node108 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x26d5e34ac3c1924475adf45472)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208841972787478, 209202979190975), (209202979190975, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node109 sound width hlo hhi state
  · exact node110 sound width hlo hhi state

theorem node118 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209022475989226 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19) 86 0x27c4c28258f26274d52e68e59f)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1874928119490374463752322665307, 1904605997398107973305699648640, 1934283875305841480943934461532, 1936908287939392069779072149560] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node119 sound width low high hstate
  · exact node120 sound width low high hstate
  · exact node121 sound width low high hstate
  · exact node122 sound width low high hstate

theorem node116 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209022475989226 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3113828904499971217582621211673, 3150792547138719939982334158239] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node117 sound width low high hstate
  · exact node118 sound width low high hstate

theorem node129 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209112727590100 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19) 86 0x27c4c28258f26274d52e68e59f) 75 0x18727cfbec7411809704e4de72)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209022475989226, 209067601789663), (209067601789663, 209112727590100)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node130 sound width hlo hhi state
  · exact node131 sound width hlo hhi state

theorem node128 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19) 86 0x27c4c28258f26274d52e68e59f) 75 0x18727cfbec7411809704e4de72)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209022475989226, 209112727590100), (209112727590100, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node129 sound width hlo hhi state
  · exact node132 sound width hlo hhi state

theorem node125 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19) 86 0x27c4c28258f26274d52e68e59f)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1871885781868953398053191797595, 1904397034904172730903262066083, 1936908287939392063142860480114] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node126 sound width low high hstate
  · exact node127 sound width low high hstate
  · exact node128 sound width low high hstate

theorem node123 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3113828904499971217582621211673, 3150792547138719939982334158239] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node124 sound width low high hstate
  · exact node125 sound width low high hstate

theorem node115 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x27c4c28258f2626d5e34ac3c19)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208841972787478, 209022475989226), (209022475989226, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node116 sound width hlo hhi state
  · exact node123 sound width hlo hhi state

theorem node134 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209022475989226 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1868293840269218141422353107803, 1900011370441211391648638398704, 1931728900613204641885781208990, 1936908287939392069211753803340] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node135 sound width low high hstate
  · exact node136 sound width low high hstate
  · exact node137 sound width low high hstate
  · exact node138 sound width low high hstate

theorem node147 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209157853390537 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26) 75 0x18727cfbec74118047c9c36b23) 86 0x282ecaf0fd18227c4c28258f26)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3159603044935216789421094702886, 3168413542731713632608601323638, 3183608152074638764345054781894] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node148 sound width low high hstate
  · exact node149 sound width low high hstate
  · exact node150 sound width low high hstate

theorem node145 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209112727590100 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26) 75 0x18727cfbec74118047c9c36b23) 86 0x282ecaf0fd18227c4c28258f26)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209112727590100, 209157853390537), (209157853390537, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node146 sound width hlo hhi state
  · exact node147 sound width hlo hhi state

theorem node143 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26) 75 0x18727cfbec74118047c9c36b23) 86 0x282ecaf0fd18227c4c28258f26)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209022475989226, 209112727590100), (209112727590100, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node144 sound width hlo hhi state
  · exact node145 sound width hlo hhi state

theorem node142 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26) 75 0x18727cfbec74118047c9c36b23)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3183608152074638760432407777062, 3216423757010562083561059373442, 3224719832416217391147238691807] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node143 sound width low high hstate
  · exact node151 sound width low high hstate
  · exact node152 sound width low high hstate

theorem node139 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209022475989226 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1868820681823402700971385277275, 1902864484881397381681769877253, 1936908287939392062802566015779] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node140 sound width low high hstate
  · exact node141 sound width low high hstate
  · exact node142 sound width low high hstate

theorem node133 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b) 86 0x28b3a1b9ee23427c4c28258f26)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208841972787478, 209022475989226), (209022475989226, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node134 sound width hlo hhi state
  · exact node139 sound width hlo hhi state

theorem node114 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x18727cfbec741172e74c3bcb5b)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150792547138719931774756731929, 3224719832416217376574182625062, 3279433379822180276343649788468] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node115 sound width low high hstate
  · exact node133 sound width low high hstate
  · exact node153 sound width low high hstate

theorem node155 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x19b685341c32818727cfbec741) 86 0x27a9fbc9e98d526d5e34ac3c19)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208841972787478, 209022475989226), (209022475989226, 209202979190975)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node156 sound width hlo hhi state
  · exact node157 sound width hlo hhi state

theorem node154 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 75 0x19b685341c32818727cfbec741)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3142505698600777502617382960153, 3208146135340328012819757701333, 3279433379822180272663549769105] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node155 sound width low high hstate
  · exact node158 sound width low high hstate
  · exact node159 sound width low high hstate

theorem node112 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209202979190975 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1836625208017481297738062935959, 1936908287939392048094491954011, 2037191367861307269891114321729, 3479093487890003849809139712808] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node113 sound width low high hstate
  · exact node114 sound width low high hstate
  · exact node154 sound width low high hstate
  · exact node160 sound width low high hstate

theorem node166 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27692e0ead83726d5e34ac3c19)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209293230791849), (209293230791849, 209383482392724)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node167 sound width hlo hhi state
  · exact node168 sound width hlo hhi state

theorem node174 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209293230791849 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27b2d370a264627692e0ead837)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209248104991412), (209248104991412, 209293230791849)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node175 sound width hlo hhi state
  · exact node176 sound width hlo hhi state

theorem node178 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209248104991412 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3156638455585075849679302436422, 3168034626117056829624753442125] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node179 sound width low high hstate
  · exact node180 sound width low high hstate

theorem node181 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209248104991412 : ℝ) ≤ DR * c) (high : DR * c ≤ (209293230791849 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3156638455585075849679302436422, 3168034626117056829624753442125] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node182 sound width low high hstate
  · exact node183 sound width low high hstate

theorem node177 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209293230791849 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209248104991412), (209248104991412, 209293230791849)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node178 sound width hlo hhi state
  · exact node181 sound width hlo hhi state

theorem node173 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209293230791849 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3145242285053099370803020617783, 3168034626117056827094295258694] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node174 sound width low high hstate
  · exact node177 sound width low high hstate

theorem node185 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209293230791849 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27b2d370a264627692e0ead837)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1917556408726479931341087537658, 1933452654657042943883199226829] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node186 sound width low high hstate
  · exact node187 sound width low high hstate

theorem node191 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209338356592286 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646) 75 0x1833f57c1a3cd1800986b179fa)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3152776051913941577577200756294, 3160309818774783780963296814155, 3168034626117056830439959831120] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node192 sound width low high hstate
  · exact node193 sound width low high hstate
  · exact node194 sound width low high hstate

theorem node189 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209293230791849 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646) 75 0x1833f57c1a3cd1800986b179fa)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209293230791849, 209338356592286), (209338356592286, 209383482392724)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node190 sound width hlo hhi state
  · exact node191 sound width hlo hhi state

theorem node188 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209293230791849 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1917556408726479931341087537658, 1933452654657042943883199226829] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node189 sound width low high hstate
  · exact node195 sound width low high hstate

theorem node184 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209293230791849 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3145242285053099370803020617783, 3168034626117056827094295258694] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node185 sound width low high hstate
  · exact node188 sound width low high hstate

theorem node172 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01800986b179fa)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209293230791849), (209293230791849, 209383482392724)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node173 sound width hlo hhi state
  · exact node184 sound width hlo hhi state

theorem node169 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1869867670934795397892785531782, 1901660162795916915269300201045, 1933452654657042940353523579386] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node170 sound width low high hstate
  · exact node171 sound width low high hstate
  · exact node172 sound width low high hstate

theorem node165 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3122449943989141909450829610009, 3168034626117056822033378891831] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node166 sound width low high hstate
  · exact node169 sound width low high hstate

theorem node197 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27692e0ead83726d5e34ac3c19)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209473733993598), (209473733993598, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node198 sound width hlo hhi state
  · exact node199 sound width hlo hhi state

theorem node202 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1804ee379df6017a289e21f120)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209473733993598), (209473733993598, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node203 sound width hlo hhi state
  · exact node204 sound width hlo hhi state

theorem node210 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209428608193161 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155400751611098238073258518086, 3165559218169101606137840115537, 3168034626117056831605560645725] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node211 sound width low high hstate
  · exact node212 sound width low high hstate
  · exact node213 sound width low high hstate

theorem node217 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209428608193161 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209428608193161, 209451171093379), (209451171093379, 209473733993598)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node218 sound width hlo hhi state
  · exact node219 sound width hlo hhi state

theorem node215 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209428608193161 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1910614534192300534426137911136, 1918227241013881338191596739312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node216 sound width low high hstate
  · exact node217 sound width low high hstate

theorem node214 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209428608193161 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3156638455585075849679302436422, 3168034626117056829624753442125] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node215 sound width low high hstate
  · exact node220 sound width low high hstate

theorem node209 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209428608193161), (209428608193161, 209473733993598)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node210 sound width hlo hhi state
  · exact node214 sound width hlo hhi state

theorem node225 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209451171093379 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3147557689190351811334841706054, 3151588960932793917881155355368, 3155620232675240528408095519676, 3168034626117056829398662538385] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node226 sound width low high hstate
  · exact node227 sound width low high hstate
  · exact node228 sound width low high hstate
  · exact node229 sound width low high hstate

theorem node223 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209428608193161 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209428608193161, 209451171093379), (209451171093379, 209473733993598)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node224 sound width hlo hhi state
  · exact node225 sound width hlo hhi state

theorem node221 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209428608193161), (209428608193161, 209473733993598)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node222 sound width hlo hhi state
  · exact node223 sound width hlo hhi state

theorem node208 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1918227241013881336501236260704, 1933452654657042944032153917056] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node209 sound width low high hstate
  · exact node221 sound width low high hstate

theorem node206 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209473733993598 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3145242285053099370803020617783, 3168034626117056827094295258694] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node207 sound width low high hstate
  · exact node208 sound width low high hstate

theorem node234 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27b2d370a264627692e0ead837) 75 0x183620625d6801804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3128202510020634836730173380663, 3136722397536864853244109565743, 3145242285053099373972141927098] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node235 sound width low high hstate
  · exact node236 sound width low high hstate
  · exact node237 sound width low high hstate

theorem node232 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27b2d370a264627692e0ead837) 75 0x183620625d6801804ee379df60)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209518859794035), (209518859794035, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node233 sound width hlo hhi state
  · exact node234 sound width hlo hhi state

theorem node231 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27b2d370a264627692e0ead837)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1918227241013881336501236260704, 1933452654657042944032153917056] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node232 sound width low high hstate
  · exact node238 sound width low high hstate

theorem node249 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209485015443707 : ℝ) ≤ DR * c) (high : DR * c ≤ (209496296893816 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node250 sound width low high hstate
  · exact node251 sound width low high hstate

theorem node247 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209496296893816 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209485015443707), (209485015443707, 209496296893816)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node248 sound width hlo hhi state
  · exact node249 sound width hlo hhi state

theorem node245 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209496296893816 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150940370319085360971806025286, 3156638455585075850944531528137] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node246 sound width low high hstate
  · exact node247 sound width low high hstate

theorem node258 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209507578343925 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3151401576570403992695831919049, 3154020016077737670122776398208, 3156638455585075851628350253926] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node259 sound width low high hstate
  · exact node260 sound width low high hstate
  · exact node261 sound width low high hstate

theorem node256 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209496296893816 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209496296893816, 209507578343925), (209507578343925, 209518859794035)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node257 sound width hlo hhi state
  · exact node258 sound width hlo hhi state

theorem node254 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209496296893816 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914420887603090937154047564528, 1918227241013881339036776978616] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node255 sound width low high hstate
  · exact node256 sound width low high hstate

theorem node252 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209496296893816 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150940370319085360971806025286, 3156638455585075850944531528137] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node253 sound width low high hstate
  · exact node254 sound width low high hstate

theorem node244 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209496296893816), (209496296893816, 209518859794035)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node245 sound width hlo hhi state
  · exact node252 sound width hlo hhi state

theorem node242 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1910614534192300534426137911136, 1918227241013881338191596739312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node243 sound width low high hstate
  · exact node244 sound width low high hstate

theorem node266 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209496296893816 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3161050756891859615126700805453, 3165463058198647882622996062024, 3168034626117056831584208843076] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node267 sound width low high hstate
  · exact node268 sound width low high hstate
  · exact node269 sound width low high hstate

theorem node264 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209496296893816), (209496296893816, 209518859794035)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node265 sound width hlo hhi state
  · exact node266 sound width hlo hhi state

theorem node262 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1910614534192300534426137911136, 1918227241013881338191596739312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node263 sound width low high hstate
  · exact node264 sound width low high hstate

theorem node241 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209518859794035 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3156638455585075849679302436422, 3168034626117056829624753442125] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node242 sound width low high hstate
  · exact node262 sound width low high hstate

theorem node277 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209530141244144), (209530141244144, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node278 sound width hlo hhi state
  · exact node279 sound width hlo hhi state

theorem node283 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209530141244144 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209524500519089), (209524500519089, 209530141244144)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node284 sound width hlo hhi state
  · exact node285 sound width hlo hhi state

theorem node281 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209530141244144 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node282 sound width low high hstate
  · exact node283 sound width low high hstate

theorem node289 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209530141244144 : ℝ) ≤ DR * c) (high : DR * c ≤ (209535781969199 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node290 sound width low high hstate
  · exact node291 sound width low high hstate

theorem node295 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209538602331726 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154501673610327166512021234571, 3155213934268578229558425607675] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node296 sound width low high hstate
  · exact node297 sound width low high hstate

theorem node293 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209535781969199 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209535781969199, 209538602331726), (209538602331726, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node294 sound width hlo hhi state
  · exact node295 sound width hlo hhi state

theorem node292 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209535781969199 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node293 sound width low high hstate
  · exact node298 sound width low high hstate

theorem node288 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209530141244144 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209530141244144, 209535781969199), (209535781969199, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node289 sound width hlo hhi state
  · exact node292 sound width hlo hhi state

theorem node286 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209530141244144 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node287 sound width low high hstate
  · exact node288 sound width low high hstate

theorem node280 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209530141244144), (209530141244144, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node281 sound width hlo hhi state
  · exact node286 sound width hlo hhi state

theorem node276 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914420887603090937154047564528, 1918227241013881339036776978616] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node277 sound width low high hstate
  · exact node280 sound width low high hstate

theorem node274 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150940370319085360971806025286, 3156638455585075850944531528137] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node275 sound width low high hstate
  · exact node276 sound width low high hstate

theorem node303 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3151173723850924130438747388361, 3153717321453291862798259355322, 3156260919055659595670748554204, 3156638455585075852125930670334] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node304 sound width low high hstate
  · exact node305 sound width low high hstate
  · exact node306 sound width low high hstate
  · exact node307 sound width low high hstate

theorem node312 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node313 sound width hlo hhi state
  · exact node314 sound width hlo hhi state

theorem node310 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209558344869418), (209558344869418, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node311 sound width hlo hhi state
  · exact node312 sound width hlo hhi state

theorem node308 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node309 sound width low high hstate
  · exact node310 sound width low high hstate

theorem node302 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x1829d3d7ad8b8181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209552704144363), (209552704144363, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node303 sound width hlo hhi state
  · exact node308 sound width hlo hhi state

theorem node317 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27ce71755e38b27c53cc91f9c9)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209547063419308), (209547063419308, 209552704144363)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node318 sound width hlo hhi state
  · exact node319 sound width hlo hhi state

theorem node325 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209544243056781 : ℝ) ≤ DR * c) (high : DR * c ≤ (209547063419308 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153986751837282498249246499723, 3154600343052930363868577270268, 3155213934268578229580334625076] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node326 sound width low high hstate
  · exact node327 sound width low high hstate
  · exact node328 sound width low high hstate

theorem node323 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209547063419308 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209544243056781), (209544243056781, 209547063419308)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node324 sound width hlo hhi state
  · exact node325 sound width hlo hhi state

theorem node322 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209547063419308 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node323 sound width low high hstate
  · exact node329 sound width low high hstate

theorem node335 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209549883781835 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182fe4b6ea615182cdc474bf66)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209549883781835, 209551293963099), (209551293963099, 209552704144363)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node336 sound width hlo hhi state
  · exact node337 sound width hlo hhi state

theorem node333 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209547063419308 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182fe4b6ea615182cdc474bf66)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209547063419308, 209549883781835), (209549883781835, 209552704144363)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node334 sound width hlo hhi state
  · exact node335 sound width hlo hhi state

theorem node331 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209547063419308 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915359541144078207778331220152, 1916298194685069981365484961638] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node332 sound width low high hstate
  · exact node333 sound width low high hstate

theorem node339 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209547063419308 : ℝ) ≤ DR * c) (high : DR * c ≤ (209549883781835 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209547063419308, 209548473600571), (209548473600571, 209549883781835)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node340 sound width hlo hhi state
  · exact node341 sound width hlo hhi state

theorem node338 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209547063419308 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209547063419308, 209549883781835), (209549883781835, 209552704144363)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node339 sound width hlo hhi state
  · exact node342 sound width hlo hhi state

theorem node330 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209547063419308 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node331 sound width low high hstate
  · exact node338 sound width low high hstate

theorem node321 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182fe4b6ea6151829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209547063419308), (209547063419308, 209552704144363)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node322 sound width hlo hhi state
  · exact node330 sound width hlo hhi state

theorem node320 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1916298194685069981157062006968, 1918175501767053528331369489941, 1918227241013881339870468797299] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node321 sound width low high hstate
  · exact node343 sound width low high hstate
  · exact node344 sound width low high hstate

theorem node316 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209552704144363 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node317 sound width low high hstate
  · exact node320 sound width low high hstate

theorem node347 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27ce71755e38b27c53cc91f9c9) 75 0x182ff3b668a561829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209558344869418), (209558344869418, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node348 sound width hlo hhi state
  · exact node349 sound width hlo hhi state

theorem node346 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27ce71755e38b27c53cc91f9c9)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1916316326179191891006647359672, 1918211764755297348034566195798, 1918227241013881339878520798197] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node347 sound width low high hstate
  · exact node350 sound width low high hstate
  · exact node351 sound width low high hstate

theorem node358 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209555524506890 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209555524506890, 209556934688154), (209556934688154, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node359 sound width hlo hhi state
  · exact node360 sound width hlo hhi state

theorem node356 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209555524506890), (209555524506890, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node357 sound width hlo hhi state
  · exact node358 sound width hlo hhi state

theorem node368 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209556934688154 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d139dbaa4fb)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209556934688154, 209557639778786), (209557639778786, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node369 sound width hlo hhi state
  · exact node370 sound width hlo hhi state

theorem node366 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209555524506890 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d139dbaa4fb)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209555524506890, 209556934688154), (209556934688154, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node367 sound width hlo hhi state
  · exact node368 sound width hlo hhi state

theorem node363 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209555524506890 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154087368172700974528152855435, 3154650651220637350230558077323, 3155213934268578229591505282299] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node364 sound width low high hstate
  · exact node365 sound width low high hstate
  · exact node366 sound width low high hstate

theorem node361 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209555524506890), (209555524506890, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node362 sound width hlo hhi state
  · exact node363 sound width hlo hhi state

theorem node355 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915372475955788538258615097528, 1916324064308486138729297451050] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node356 sound width low high hstate
  · exact node361 sound width low high hstate

theorem node372 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209555524506890), (209555524506890, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node373 sound width hlo hhi state
  · exact node374 sound width hlo hhi state

theorem node377 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209555524506890 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209555524506890, 209556934688154), (209556934688154, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node378 sound width hlo hhi state
  · exact node379 sound width hlo hhi state

theorem node375 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209555524506890), (209555524506890, 209558344869418)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node376 sound width hlo hhi state
  · exact node377 sound width hlo hhi state

theorem node371 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915372475955788538258615097528, 1916324064308486138729297451050] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node372 sound width low high hstate
  · exact node375 sound width low high hstate

theorem node354 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209558344869418 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node355 sound width low high hstate
  · exact node371 sound width low high hstate

theorem node387 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154609189535886629501074333179, 3154911561902230177753809616393, 3155213934268578229649439091514] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node388 sound width low high hstate
  · exact node389 sound width low high hstate
  · exact node390 sound width low high hstate

theorem node385 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209559755050681), (209559755050681, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node386 sound width hlo hhi state
  · exact node387 sound width hlo hhi state

theorem node383 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154501673610327166512021234571, 3155213934268578229558425607675] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node384 sound width low high hstate
  · exact node385 sound width low high hstate

theorem node398 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155035869104012086215719213875, 3155213934268578229677040835023] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node399 sound width low high hstate
  · exact node400 sound width low high hstate

theorem node396 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209561870322577), (209561870322577, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node397 sound width hlo hhi state
  · exact node398 sound width hlo hhi state

theorem node394 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154857803939450446314486554107, 3155213934268578229637502425907] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node395 sound width low high hstate
  · exact node396 sound width low high hstate

theorem node409 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60) 86 0x27d30bcb7d86c27d27880b99cf)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209562927958525), (209562927958525, 209563280503841)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node410 sound width hlo hhi state
  · exact node411 sound width hlo hhi state

theorem node407 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155035869104012086215719213875, 3155213934268578229677040835023] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node408 sound width low high hstate
  · exact node409 sound width low high hstate

theorem node415 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563633049157 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60) 86 0x27d30bcb7d86c27d27880b99cf)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155124901686292906166335543759, 3155213934268578229696810039581] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node416 sound width low high hstate
  · exact node417 sound width low high hstate

theorem node420 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563633049157 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60) 86 0x27d30bcb7d86c27d27880b99cf) 86 0x27d30bcb7d86c27d2c2261b91d)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915238237120262389467025362784, 1915305356538025463967062866554, 1915372475955788538455006652754] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node421 sound width low high hstate
  · exact node422 sound width low high hstate
  · exact node423 sound width low high hstate

theorem node418 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563633049157 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60) 86 0x27d30bcb7d86c27d27880b99cf)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155124901686292906166335543759, 3155213934268578229696810039581] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node419 sound width low high hstate
  · exact node420 sound width low high hstate

theorem node414 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60) 86 0x27d30bcb7d86c27d27880b99cf)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209563280503841, 209563633049157), (209563633049157, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node415 sound width hlo hhi state
  · exact node418 sound width hlo hhi state

theorem node412 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155035869104012086215719213875, 3155213934268578229677040835023] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node413 sound width low high hstate
  · exact node414 sound width low high hstate

theorem node406 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33) 75 0x182ce6fa5982a182c135d9cf60)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209563280503841), (209563280503841, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node407 sound width hlo hhi state
  · exact node412 sound width hlo hhi state

theorem node403 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb) 86 0x27d30bcb7d86c27d1e535f5b33)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914860828925326539379623778488, 1915116652440557538916806035094, 1915372475955788538413105925984] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node404 sound width low high hstate
  · exact node405 sound width low high hstate
  · exact node406 sound width low high hstate

theorem node401 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154857803939450446314486554107, 3155213934268578229637502425907] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node402 sound width low high hstate
  · exact node403 sound width low high hstate

theorem node393 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d30bcb7d86c27d0bea06ddfb)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209562575413209), (209562575413209, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node394 sound width hlo hhi state
  · exact node401 sound width hlo hhi state

theorem node391 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154501673610327166512021234571, 3155213934268578229558425607675] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node392 sound width low high hstate
  · exact node393 sound width low high hstate

theorem node382 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node383 sound width hlo hhi state
  · exact node391 sound width hlo hhi state

theorem node429 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209559755050681 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154674851141278584727792208496, 3154944392704926155373126298165, 3155213934268578229656728994128] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node430 sound width low high hstate
  · exact node431 sound width low high hstate
  · exact node432 sound width low high hstate

theorem node436 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209560460141313 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70) 86 0x27d30bcb7d86c27d205549916e)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209559755050681, 209560107595997), (209560107595997, 209560460141313)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node437 sound width hlo hhi state
  · exact node438 sound width hlo hhi state

theorem node441 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209560812686629 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70) 86 0x27d30bcb7d86c27d205549916e)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155028771917257505689465098606, 3155121353092917867697135248786, 3155213934268578229696022093567] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node442 sound width low high hstate
  · exact node443 sound width low high hstate
  · exact node444 sound width low high hstate

theorem node439 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209560460141313 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70) 86 0x27d30bcb7d86c27d205549916e)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209560460141313, 209560812686629), (209560812686629, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node440 sound width hlo hhi state
  · exact node441 sound width hlo hhi state

theorem node435 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70) 86 0x27d30bcb7d86c27d205549916e)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209559755050681, 209560460141313), (209560460141313, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node436 sound width hlo hhi state
  · exact node439 sound width hlo hhi state

theorem node433 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154896634250675125974990539376, 3155213934268578229646124487022] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node434 sound width low high hstate
  · exact node435 sound width low high hstate

theorem node428 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0feddb4a70)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209559755050681), (209559755050681, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node429 sound width hlo hhi state
  · exact node433 sound width hlo hhi state

theorem node425 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153944734196965814997555209099, 3154579334232772022233401834612, 3155213934268578229575669729904] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node426 sound width low high hstate
  · exact node427 sound width low high hstate
  · exact node428 sound width low high hstate

theorem node452 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561870322577 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154880826062877970960790865925, 3155047380165728100303854721072, 3155213934268578229679596804174] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node453 sound width low high hstate
  · exact node454 sound width low high hstate
  · exact node455 sound width low high hstate

theorem node459 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562222867893 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805) 86 0x27d30bcb7d86c27d27a01e1038)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561870322577, 209562046595235), (209562046595235, 209562222867893)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node460 sound width hlo hhi state
  · exact node461 sound width hlo hhi state

theorem node462 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562222867893 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805) 86 0x27d30bcb7d86c27d27a01e1038)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155074674229270180995140554808, 3155144304248924205344505232050, 3155213934268578229701118273935] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node463 sound width low high hstate
  · exact node464 sound width low high hstate
  · exact node465 sound width low high hstate

theorem node458 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805) 86 0x27d30bcb7d86c27d27a01e1038)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561870322577, 209562222867893), (209562222867893, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node459 sound width hlo hhi state
  · exact node462 sound width hlo hhi state

theorem node456 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155037687941921416893121710085, 3155213934268578229677444698168] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node457 sound width low high hstate
  · exact node458 sound width low high hstate

theorem node451 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 86 0x27d30bcb7d86c27d1e83844805)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209561870322577), (209561870322577, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node452 sound width hlo hhi state
  · exact node456 sound width hlo hhi state

theorem node449 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154861441615269107669291546527, 3155213934268578229638310152197] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node450 sound width low high hstate
  · exact node451 sound width low high hstate

theorem node475 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562927958525 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 86 0x27d30bcb7d86c27d288b23837a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155134689958548986492774220666, 3155213934268578229698983472627] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node476 sound width low high hstate
  · exact node477 sound width low high hstate

theorem node473 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 86 0x27d30bcb7d86c27d288b23837a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209562927958525), (209562927958525, 209563280503841)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node474 sound width hlo hhi state
  · exact node475 sound width hlo hhi state

theorem node471 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155055445648519743268969197192, 3155213934268578229681387701114] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node472 sound width low high hstate
  · exact node473 sound width low high hstate

theorem node483 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563633049157 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 75 0x182d732a4965a182ce6fa5982a) 86 0x27d30bcb7d86c27d299fcbe2f9)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155078326138269608298257572601, 3155146130203421667192768667861, 3155213934268578229701523717280] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node484 sound width low high hstate
  · exact node485 sound width low high hstate
  · exact node486 sound width low high hstate

theorem node487 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563633049157 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 75 0x182d732a4965a182ce6fa5982a) 86 0x27d30bcb7d86c27d299fcbe2f9)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915445394192254885332085217322, 1915518312428721232210451378298, 1915541951946888188923268745418] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node488 sound width low high hstate
  · exact node489 sound width low high hstate
  · exact node490 sound width low high hstate

theorem node482 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 75 0x182d732a4965a182ce6fa5982a) 86 0x27d30bcb7d86c27d299fcbe2f9)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209563280503841, 209563633049157), (209563633049157, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node483 sound width hlo hhi state
  · exact node487 sound width hlo hhi state

theorem node479 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88) 75 0x182d732a4965a182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154938764359133102041472118408, 3155076349313855665853117230470, 3155213934268578229686029247225] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node480 sound width low high hstate
  · exact node481 sound width low high hstate
  · exact node482 sound width low high hstate

theorem node478 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915541951946888188890886543402, 1915711427937992342949121529434, 1915753840521100046125391647883] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node479 sound width low high hstate
  · exact node491 sound width low high hstate
  · exact node492 sound width low high hstate

theorem node470 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a) 86 0x27d30bcb7d86c27d20598f2e88)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209563280503841), (209563280503841, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node471 sound width hlo hhi state
  · exact node478 sound width hlo hhi state

theorem node467 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f) 75 0x182e226f70057182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154579979788348787650760587167, 3154896957028461256821359150245, 3155213934268578229646196158088] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node468 sound width low high hstate
  · exact node469 sound width low high hstate
  · exact node470 sound width low high hstate

theorem node466 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915753840521100046050129188906, 1916135205086416057314655535191, 1916324064308486138898657339525] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node467 sound width low high hstate
  · exact node493 sound width low high hstate
  · exact node494 sound width low high hstate

theorem node448 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d30bcb7d86c27d0c4a50b79f)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209562575413209), (209562575413209, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node449 sound width hlo hhi state
  · exact node466 sound width hlo hhi state

theorem node445 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153803963655355252636156027787, 3154508948961964489221631219411, 3155213934268578229560041060255] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node446 sound width low high hstate
  · exact node447 sound width low high hstate
  · exact node448 sound width low high hstate

theorem node424 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node425 sound width hlo hhi state
  · exact node445 sound width hlo hhi state

theorem node381 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d30bcb7d86c27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915372475955788538258615097528, 1916324064308486138729297451050] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node382 sound width low high hstate
  · exact node424 sound width low high hstate

theorem node502 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209560460141313 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d4fd0ff139b27d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155404518706093781449889536108, 3155595103143613836825145444705, 3155815093656116909846679403095] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node503 sound width low high hstate
  · exact node504 sound width low high hstate
  · exact node505 sound width low high hstate

theorem node500 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d4fd0ff139b27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209559755050681, 209560460141313), (209560460141313, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node501 sound width hlo hhi state
  · exact node502 sound width hlo hhi state

theorem node498 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d4fd0ff139b27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209559755050681), (209559755050681, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node499 sound width hlo hhi state
  · exact node500 sound width hlo hhi state

theorem node497 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155815093656116909762042910828, 3156416253043655589940990776219, 3156638455585075852160421744330] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node498 sound width low high hstate
  · exact node506 sound width low high hstate
  · exact node507 sound width low high hstate

theorem node518 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562222867893 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bf413085f4) 86 0x27d3e77d2695e27d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155297086451916500017786378348, 3155380238635259273937084376750, 3155479528000530921036707591409] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node519 sound width low high hstate
  · exact node520 sound width low high hstate
  · exact node521 sound width low high hstate

theorem node516 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bf413085f4) 86 0x27d3e77d2695e27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561870322577, 209562222867893), (209562222867893, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node517 sound width hlo hhi state
  · exact node518 sound width hlo hhi state

theorem node514 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bf413085f4) 86 0x27d3e77d2695e27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209561870322577), (209561870322577, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node515 sound width hlo hhi state
  · exact node516 sound width hlo hhi state

theorem node513 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bf413085f4)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155479528000530920999780604012, 3155745121732488115941582989662, 3155870061803305718588455582289] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node514 sound width low high hstate
  · exact node522 sound width low high hstate
  · exact node523 sound width low high hstate

theorem node510 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914785171132313860842465188024, 1915078823544048947831613649855, 1915372475955788538404706223604] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node511 sound width low high hstate
  · exact node512 sound width low high hstate
  · exact node513 sound width low high hstate

theorem node532 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c) 75 0x182ce6fa5982a182c7636f096f)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155338527777982975724351903852, 3155463121287387721759789880136, 3155512080000357444112702393892] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node533 sound width low high hstate
  · exact node534 sound width low high hstate
  · exact node535 sound width low high hstate

theorem node529 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915099830978377626573545987556, 1915236153467083082500379540148, 1915372475955788538439640484207] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node530 sound width low high hstate
  · exact node531 sound width low high hstate
  · exact node532 sound width low high hstate

theorem node541 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563633049157 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c) 75 0x182ce6fa5982a182c5dbc43fa8) 86 0x27d3869efc89627d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915225165577533486181908758440, 1915298820766658760511806676597, 1915372475955788538453555419983] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node542 sound width low high hstate
  · exact node543 sound width low high hstate
  · exact node544 sound width low high hstate

theorem node545 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563633049157 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c) 75 0x182ce6fa5982a182c5dbc43fa8) 86 0x27d3869efc89627d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915289517945188734607443640232, 1915372475955788538451489778665] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node546 sound width low high hstate
  · exact node547 sound width low high hstate

theorem node540 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c) 75 0x182ce6fa5982a182c5dbc43fa8) 86 0x27d3869efc89627d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209563280503841, 209563633049157), (209563633049157, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node541 sound width hlo hhi state
  · exact node545 sound width hlo hhi state

theorem node539 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c) 75 0x182ce6fa5982a182c5dbc43fa8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155362421980824748516496103532, 3155510909693075770949011228822, 3155512080000357444123313551553] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node540 sound width low high hstate
  · exact node548 sound width low high hstate
  · exact node549 sound width low high hstate

theorem node536 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915040643913389323089025490404, 1915206559934588930744977123110, 1915372475955788538433069399976] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node537 sound width low high hstate
  · exact node538 sound width low high hstate
  · exact node539 sound width low high hstate

theorem node528 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4) 86 0x27d4026a4e08327d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209563280503841), (209563280503841, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node529 sound width hlo hhi state
  · exact node536 sound width hlo hhi state

theorem node527 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c) 75 0x182ce6fa5982a182bc2fbcdde4)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155512080000357444057371760748, 3155810225732141162063993299075, 3155870061803305718602911574171] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node528 sound width low high hstate
  · exact node550 sound width low high hstate
  · exact node551 sound width low high hstate

theorem node524 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914666477014715739767943387320, 1915019476485252139067811046302, 1915372475955788538391528529380] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node525 sound width low high hstate
  · exact node526 sound width low high hstate
  · exact node527 sound width low high hstate

theorem node509 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8) 86 0x27d52a87e674927d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209562575413209), (209562575413209, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node510 sound width hlo hhi state
  · exact node524 sound width hlo hhi state

theorem node508 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155870061803305718470508271724, 3156526189338033207370126878537, 3156638455585075852184832505382] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node509 sound width low high hstate
  · exact node552 sound width low high hstate
  · exact node553 sound width low high hstate

theorem node496 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ce6fa5982a1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node497 sound width hlo hhi state
  · exact node508 sound width hlo hhi state

theorem node556 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209559755050681 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209559049960049), (209559049960049, 209559755050681)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node557 sound width hlo hhi state
  · exact node558 sound width hlo hhi state

theorem node560 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209560460141313 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209559755050681, 209560107595997), (209560107595997, 209560460141313)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node561 sound width hlo hhi state
  · exact node562 sound width hlo hhi state

theorem node564 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209560460141313 : ℝ) ≤ DR * c) (high : DR * c ≤ (209560812686629 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209560460141313, 209560636413971), (209560636413971, 209560812686629)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node565 sound width hlo hhi state
  · exact node566 sound width hlo hhi state

theorem node563 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209560460141313 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209560460141313, 209560812686629), (209560812686629, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node564 sound width hlo hhi state
  · exact node567 sound width hlo hhi state

theorem node559 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209559755050681 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209559755050681, 209560460141313), (209560460141313, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node560 sound width hlo hhi state
  · exact node563 sound width hlo hhi state

theorem node555 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561165231945 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209559755050681), (209559755050681, 209561165231945)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node556 sound width hlo hhi state
  · exact node559 sound width hlo hhi state

theorem node570 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209561870322577 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155333013082427038080597219436, 3155452091896275846471056002908, 3156638455585075851946334963276] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node571 sound width low high hstate
  · exact node572 sound width low high hstate
  · exact node573 sound width low high hstate

theorem node574 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561870322577 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155352301916859408363522873452, 3155490669565140587041190292561, 3156638455585075851954900926518] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node575 sound width low high hstate
  · exact node576 sound width low high hstate
  · exact node577 sound width low high hstate

theorem node569 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209562575413209 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209561870322577), (209561870322577, 209562575413209)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node570 sound width hlo hhi state
  · exact node574 sound width hlo hhi state

theorem node580 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d38e352853a27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209562927958525), (209562927958525, 209563280503841)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node581 sound width hlo hhi state
  · exact node582 sound width hlo hhi state

theorem node579 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563280503841 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155371593624318124931182745708, 3155529252980058020180793656634, 3156638455585075851963468165640] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node580 sound width low high hstate
  · exact node583 sound width low high hstate
  · exact node584 sound width low high hstate

theorem node588 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563633049157 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d39dbdfc0ea27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209563633049157, 209563809321815), (209563809321815, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node589 sound width hlo hhi state
  · exact node590 sound width hlo hhi state

theorem node586 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a) 86 0x27d39dbdfc0ea27d30bcb7d86c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209563280503841, 209563633049157), (209563633049157, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node587 sound width hlo hhi state
  · exact node588 sound width hlo hhi state

theorem node585 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209563280503841 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155390373659191784278360316012, 3155566813049805338879318802666, 3156638455585075851971808176488] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node586 sound width low high hstate
  · exact node591 sound width low high hstate
  · exact node592 sound width low high hstate

theorem node578 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209562575413209 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209562575413209, 209563280503841), (209563280503841, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node579 sound width hlo hhi state
  · exact node585 sound width hlo hhi state

theorem node568 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209561165231945 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209561165231945, 209562575413209), (209562575413209, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node569 sound width hlo hhi state
  · exact node578 sound width hlo hhi state

theorem node554 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c) 75 0x182ffa1d0579c182ce6fa5982a)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node555 sound width hlo hhi state
  · exact node568 sound width hlo hhi state

theorem node495 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8) 86 0x27d7a6219cd4d27d30bcb7d86c)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1915372475955788538258615097528, 1916324064308486138729297451050] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node496 sound width low high hstate
  · exact node554 sound width low high hstate

theorem node380 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3155213934268578229400271971211, 3156638455585075851893453346924] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node381 sound width low high hstate
  · exact node495 sound width low high hstate

theorem node353 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x182ffa1d0579c1829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209558344869418), (209558344869418, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node354 sound width hlo hhi state
  · exact node380 sound width hlo hhi state

theorem node593 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b) 75 0x183620625d680182ffa1d0579c)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209558344869418), (209558344869418, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node594 sound width hlo hhi state
  · exact node595 sound width hlo hhi state

theorem node352 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8) 86 0x27d7a6219cd4d27ce71755e38b)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1916324064308486138518002391224, 1918227241013881339459367098268] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node353 sound width low high hstate
  · exact node593 sound width low high hstate

theorem node345 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3153789412952080606590783322569, 3156638455585075851577146073995] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node346 sound width low high hstate
  · exact node352 sound width low high hstate

theorem node315 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209552704144363), (209552704144363, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node316 sound width hlo hhi state
  · exact node345 sound width hlo hhi state

theorem node301 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0) 86 0x27d7a6219cd4d27c53cc91f9c9)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914420887603090937154047564528, 1918227241013881339036776978616] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node302 sound width low high hstate
  · exact node315 sound width low high hstate

theorem node299 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150940370319085360971806025286, 3156638455585075850944531528137] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node300 sound width low high hstate
  · exact node301 sound width low high hstate

theorem node273 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646) 75 0x183620625d680181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209541422694254), (209541422694254, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node274 sound width hlo hhi state
  · exact node299 sound width hlo hhi state

theorem node271 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27d7a6219cd4d27b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1910614534192300534426137911136, 1918227241013881338191596739312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node272 sound width low high hstate
  · exact node273 sound width low high hstate

theorem node602 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8bfbc65c2727d7a6219cd4d) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209530141244144), (209530141244144, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node603 sound width hlo hhi state
  · exact node604 sound width hlo hhi state

theorem node600 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8bfbc65c2727d7a6219cd4d)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914420887603090937154047564528, 1918227241013881339036776978616] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node601 sound width low high hstate
  · exact node602 sound width low high hstate

theorem node599 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3161930654848438946557985410381, 3167222854111806545680941866023, 3168034626117056831974962031362] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node600 sound width low high hstate
  · exact node605 sound width low high hstate
  · exact node606 sound width low high hstate

theorem node614 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209558344869418 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8af09f8e1727d7a6219cd4d) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209558344869418, 209561165231945), (209561165231945, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node615 sound width hlo hhi state
  · exact node616 sound width hlo hhi state

theorem node612 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209552704144363 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8af09f8e1727d7a6219cd4d) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209552704144363, 209558344869418), (209558344869418, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node613 sound width hlo hhi state
  · exact node614 sound width hlo hhi state

theorem node610 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8af09f8e1727d7a6219cd4d) 75 0x183620625d6801829d3d7ad8b8)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209541422694254, 209552704144363), (209552704144363, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node611 sound width hlo hhi state
  · exact node612 sound width hlo hhi state

theorem node608 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0) 86 0x27e8af09f8e1727d7a6219cd4d)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1914420887603090937154047564528, 1918227241013881339036776978616] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node609 sound width low high hstate
  · exact node610 sound width low high hstate

theorem node607 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209541422694254 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3161910469445629843075176713549, 3167182483306188338710842412567, 3168034626117056831965997911778] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node608 sound width low high hstate
  · exact node617 sound width low high hstate
  · exact node618 sound width low high hstate

theorem node598 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d) 75 0x183620625d680181d874cfdaf0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209541422694254), (209541422694254, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node599 sound width hlo hhi state
  · exact node607 sound width hlo hhi state

theorem node596 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60) 86 0x27fc78d29745527d7a6219cd4d)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1910614534192300534426137911136, 1918227241013881338191596739312] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node597 sound width low high hstate
  · exact node598 sound width low high hstate

theorem node270 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3156638455585075849679302436422, 3168034626117056829624753442125] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node271 sound width low high hstate
  · exact node596 sound width low high hstate

theorem node240 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x183620625d6801804ee379df60)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209518859794035), (209518859794035, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node241 sound width hlo hhi state
  · exact node270 sound width hlo hhi state

theorem node625 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209530141244144 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680) 86 0x27d1100a3e23127b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3150529279930553656233079481926, 3152564688111263978600472612843, 3154600096291974300245868460302] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node626 sound width low high hstate
  · exact node627 sound width low high hstate
  · exact node628 sound width low high hstate

theorem node623 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209541422694254 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680) 86 0x27d1100a3e23127b2d370a2646)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209530141244144), (209530141244144, 209541422694254)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node624 sound width hlo hhi state
  · exact node625 sound width hlo hhi state

theorem node622 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680) 86 0x27d1100a3e23127b2d370a2646)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209518859794035, 209541422694254), (209541422694254, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node623 sound width hlo hhi state
  · exact node629 sound width hlo hhi state

theorem node621 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209518859794035 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3154600096291974298619968366150, 3163957907530853727053478617649, 3168034626117056831249998257693] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node622 sound width low high hstate
  · exact node630 sound width low high hstate
  · exact node631 sound width low high hstate

theorem node619 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646) 75 0x1867528d1cda0183620625d680)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209473733993598, 209518859794035), (209518859794035, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node620 sound width hlo hhi state
  · exact node621 sound width hlo hhi state

theorem node239 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60) 86 0x27fc78d29745527b2d370a2646)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1918227241013881336501236260704, 1933452654657042944032153917056] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node240 sound width low high hstate
  · exact node619 sound width low high hstate

theorem node230 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209473733993598 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3145242285053099370803020617783, 3168034626117056827094295258694] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node231 sound width low high hstate
  · exact node239 sound width low high hstate

theorem node205 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837) 75 0x1867528d1cda01804ee379df60)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209473733993598), (209473733993598, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node206 sound width hlo hhi state
  · exact node230 sound width hlo hhi state

theorem node200 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86) 86 0x27fc78d29745527692e0ead837)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1872551000084396513742115531654, 1903001827370719725589597647136, 1933452654657042940651432959840] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node201 sound width low high hstate
  · exact node202 sound width low high hstate
  · exact node205 sound width low high hstate

theorem node196 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3122449943989141909450829610009, 3168034626117056822033378891831] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node197 sound width low high hstate
  · exact node200 sound width low high hstate

theorem node164 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x1867528d1cda0176eebf2b6b86)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209383482392724), (209383482392724, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node165 sound width hlo hhi state
  · exact node196 sound width hlo hhi state

theorem node633 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209383482392724 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x195fb92782fbb1867528d1cda0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3122449943989141909450829610009, 3168034626117056822033378891831] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node634 sound width low high hstate
  · exact node635 sound width low high hstate

theorem node638 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x195fb92782fbb1867528d1cda0) 86 0x27fc78d29745527692e0ead837)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209383482392724, 209473733993598), (209473733993598, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node639 sound width hlo hhi state
  · exact node640 sound width hlo hhi state

theorem node636 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x195fb92782fbb1867528d1cda0)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3122449943989141909450829610009, 3168034626117056822033378891831] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node637 sound width low high hstate
  · exact node638 sound width low high hstate

theorem node632 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19) 75 0x195fb92782fbb1867528d1cda0)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209383482392724), (209383482392724, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node633 sound width hlo hhi state
  · exact node636 sound width hlo hhi state

theorem node162 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x27fc78d29745526d5e34ac3c19)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1856576332659319408223283623831, 1933452654657042930342902328198, 2010328976654770914275330477472, 3479093487890003843844490670011] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node163 sound width low high hstate
  · exact node164 sound width low high hstate
  · exact node632 sound width low high hstate
  · exact node641 sound width low high hstate

theorem node644 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209383482392724 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x29230e5a6ac9227fc78d297455)) : Q := by
  refine of_pair_partition width (p := 4) (q := 11)
    (by decide +kernel) (by decide +kernel) state [1890538212520962872644367333271, 1921604245037627686743563579820, 1952670277554296944942589445563, 3479093487890003831041687607755] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node645 sound width low high hstate
  · exact node646 sound width low high hstate
  · exact node647 sound width low high hstate
  · exact node648 sound width low high hstate

theorem node642 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19) 86 0x29230e5a6ac9227fc78d297455)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(209202979190975, 209383482392724), (209383482392724, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node643 sound width hlo hhi state
  · exact node644 sound width hlo hhi state

theorem node161 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (209202979190975 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [3168034626117056811911546158105, 3259203990372891140676272092245, 3279433379822180284000671018130] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact node162 sound width low high hstate
  · exact node642 sound width low high hstate
  · exact node649 sound width low high hstate

theorem node111 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (upd2 (ginit 209563985594473) 86 0x29646bb6423c026d5e34ac3c19)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208841972787478, 209202979190975), (209202979190975, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node112 sound width hlo hhi state
  · exact node161 sound width hlo hhi state

theorem node106 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208841972787478 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  refine of_pair_partition width (p := 5) (q := 6)
    (by decide +kernel) (by decide +kernel) state [2874297143900273440651522389911, 3076865261861226962010955338866, 3279433379822180243513340083225, 3479093487890004125642276479936] (by decide +kernel) (by decide +kernel) ?_
  intro window mem hstate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact node107 sound width low high hstate
  · exact node108 sound width low high hstate
  · exact node111 sound width low high hstate
  · exact node650 sound width low high hstate

theorem node59 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (208119959980483 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(208119959980483, 208841972787478), (208841972787478, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node60 sound width hlo hhi state
  · exact node106 sound width hlo hhi state

theorem node30 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (206675934366493 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(206675934366493, 208119959980483), (208119959980483, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node31 sound width hlo hhi state
  · exact node59 sound width hlo hhi state

theorem node0 {c : ℝ} {x : ℕ → Fin 3 → ℝ} {Q : Prop}
    (sound : PlainOk row c x Q plain) (width : nv row ≤ 12)
    (low : (203787883138514 : ℝ) ≤ DR * c) (high : DR * c ≤ (209563985594473 : ℝ))
    (state : SInv row (gmat x) (ginit 209563985594473)) : Q := by
  obtain ⟨window, mem, hlo, hhi⟩ := exists_interval_of_chain
    (windows := [(203787883138514, 206675934366493), (206675934366493, 209563985594473)]) (by decide +kernel) low high
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact node1 sound width hlo hhi state
  · exact node30 sound width hlo hhi state

theorem near_rule : GramNear gpar12 row nd12.n (frameCoords twelveFrame) (1 / (nd12.E : ℝ)) := by
  intro c x hu horient hsat
  have hfaces : ∀ f ∈ orientationFaces, WalkFrom row (lastN f) f := by
    intro f hf
    exact walkB_true (allL_true (by decide +kernel : allL orientationFaces (fun g =>
      walkB row g (lastN g)) = true) f hf)
  have hentries : allLt orientationCount (fun i => entryOk true row orientationFaces orientationEntries i) = true := by
    decide +kernel
  have O : OriOk true orientationEntries orientationCount row x := fun _ =>
    ⟨horient, entries_sound hfaces hentries⟩
  obtain ⟨hnv, hwf⟩ := wfB_true (by decide +kernel : wfB row = true)
  have sound := plainN_sound_of_orientations nearEnc_twelveFrame hu O hsat hnv hwf
    (fs := []) (by simp only [List.not_mem_nil, false_implies, implies_true])
  have low : (203787883138514 : ℝ) ≤ DR * c := by
    have h := hsat.lo
    change (181 : ℝ) ≤ 250*c at h
    rw [← DN_cast]
    norm_num only [DN, Nat.cast_ofNat]
    linarith only [h]
  have high : DR * c ≤ (209563985594473 : ℝ) := by
    have h := hsat.hi
    change (281474976710656 : ℝ)*c ≤ 209563985594473 at h
    simpa only [← DN_cast, DN, Nat.cast_ofNat] using h
  exact node0 sound hnv low high (ginit_inv hsat hnv high (by decide +kernel))

theorem congruent_of_packed_leaf {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab12 s.walk.length l 30362) :
    Congruent s.packing.val rhombicuboctahedralLines := congruent_of_near_rule s he hm near_rule

end LinePackings.Certificates.Geometry.Near30362
