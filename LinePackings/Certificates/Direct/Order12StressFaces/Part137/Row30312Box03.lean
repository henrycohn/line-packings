module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.box30312_3_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.box30312_3_gram38

/-! # Gram checks for row 30312 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30312_3_gram0 : Tree 12 := .split 4 0x98a4a49898a46175 1 6 (40653626446549) box30312_3_gram1 box30312_3_gram38
private theorem box30312_3_gram0_checked : box30312_3_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_start = true :=
  Tree.checkToFrom_split_eq box30312_3_gram0_run box30312_3_gram0_left_eq box30312_3_gram0_right_eq box30312_3_gram1_checked box30312_3_gram38_checked

def box30312_3 : CoherenceTree 12 := .box box30312_3_gram0

theorem box30312_3_checked : box30312_3.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30312_3_gram0)
    box30312_3_start_eq box30312_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
