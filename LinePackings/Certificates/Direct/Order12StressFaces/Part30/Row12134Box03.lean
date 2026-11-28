module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.box12134_3_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.box12134_3_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.box12134_3_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box03.box12134_3_gram124

/-! # Gram checks for row 12134 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_3_gram1 : Tree 12 := .split 1 0xb398 3 10 (-111046945961444) box12134_3_gram2 box12134_3_gram39
private theorem box12134_3_gram1_checked : box12134_3_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_3_gram1_run box12134_3_gram1_left_eq box12134_3_gram1_right_eq box12134_3_gram2_checked box12134_3_gram39_checked

def box12134_3_gram92 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box12134_3_gram93 box12134_3_gram124
private theorem box12134_3_gram92_checked : box12134_3_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_3_gram92_run box12134_3_gram92_left_eq box12134_3_gram92_right_eq box12134_3_gram93_checked box12134_3_gram124_checked

def box12134_3_gram0 : Tree 12 := .split 10 0x213032102130321095b896b586b5b76565b22130 3 9 (111046945961443) box12134_3_gram1 box12134_3_gram92
private theorem box12134_3_gram0_checked : box12134_3_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_3_start = true :=
  Tree.checkToFrom_split_eq box12134_3_gram0_run box12134_3_gram0_left_eq box12134_3_gram0_right_eq box12134_3_gram1_checked box12134_3_gram92_checked

def box12134_3 : CoherenceTree 12 := .box box12134_3_gram0

theorem box12134_3_checked : box12134_3.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12134_3_gram0)
    box12134_3_start_eq box12134_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
