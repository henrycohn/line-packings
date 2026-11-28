module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.box30251_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box05.box30251_5_gram62

/-! # Gram checks for row 30251 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30251_5_gram0 : Tree 12 := .split 6 0x6582a65276b8826565823180 0 5 (112494026408898) box30251_5_gram1 box30251_5_gram62
private theorem box30251_5_gram0_checked : box30251_5_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_5_start = true :=
  Tree.checkToFrom_split_eq box30251_5_gram0_run box30251_5_gram0_left_eq box30251_5_gram0_right_eq box30251_5_gram1_checked box30251_5_gram62_checked

def box30251_5 : CoherenceTree 12 := .box box30251_5_gram0

theorem box30251_5_checked : box30251_5.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30251_5_gram0)
    box30251_5_start_eq box30251_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
