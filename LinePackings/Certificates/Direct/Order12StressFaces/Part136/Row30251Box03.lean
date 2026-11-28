module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03.box30251_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03.box30251_3_gram60

/-! # Gram checks for row 30251 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30251_3_gram0 : Tree 12 := .split 5 0x6582a652826565823180 0 5 (111046945961443) box30251_3_gram1 box30251_3_gram60
private theorem box30251_3_gram0_checked : box30251_3_gram0.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_start = true :=
  Tree.checkToFrom_split_eq box30251_3_gram0_run box30251_3_gram0_left_eq box30251_3_gram0_right_eq box30251_3_gram1_checked box30251_3_gram60_checked

def box30251_3 : CoherenceTree 12 := .box box30251_3_gram0

theorem box30251_3_checked : box30251_3.withAngles row30251Pattern row30251Orientation.signs row30251Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30251Pattern) (s := row30251Orientation.signs) (cuts := row30251Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30251_3_gram0)
    box30251_3_start_eq box30251_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
