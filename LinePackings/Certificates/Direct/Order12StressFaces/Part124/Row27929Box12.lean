module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.box27929_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.box27929_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.box27929_12_gram50

/-! # Gram checks for row 27929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27929_12_gram1 : Tree 12 := .split 0 0x0 0 7 (97621829660532) box27929_12_gram2 box27929_12_gram21
private theorem box27929_12_gram1_checked : box27929_12_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram1_run box27929_12_gram1_left_eq box27929_12_gram1_right_eq box27929_12_gram2_checked box27929_12_gram21_checked

def box27929_12_gram0 : Tree 12 := .split 5 0xa784a184756370926481 3 7 (120321873988820) box27929_12_gram1 box27929_12_gram50
private theorem box27929_12_gram0_checked : box27929_12_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_start = true :=
  Tree.checkToFrom_split_eq box27929_12_gram0_run box27929_12_gram0_left_eq box27929_12_gram0_right_eq box27929_12_gram1_checked box27929_12_gram50_checked

def box27929_12 : CoherenceTree 12 := .box box27929_12_gram0

theorem box27929_12_checked : box27929_12.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27929_12_gram0)
    box27929_12_start_eq box27929_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
