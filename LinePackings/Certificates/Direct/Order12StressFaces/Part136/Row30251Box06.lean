module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.box30251_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box06.box30251_6_gram12

/-! # Gram checks for row 30251 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30251_6_gram0 : Tree 12 := .split 6 0x6582a65276b8826565823180 3 5 (-113219021286511) box30251_6_gram1 box30251_6_gram12
private theorem box30251_6_gram0_checked : box30251_6_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_6_start = true :=
  Tree.checkToFrom_split_eq box30251_6_gram0_run box30251_6_gram0_left_eq box30251_6_gram0_right_eq box30251_6_gram1_checked box30251_6_gram12_checked

def box30251_6 : CoherenceTree 12 := .box box30251_6_gram0

theorem box30251_6_checked : box30251_6.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30251_6_gram0)
    box30251_6_start_eq box30251_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
