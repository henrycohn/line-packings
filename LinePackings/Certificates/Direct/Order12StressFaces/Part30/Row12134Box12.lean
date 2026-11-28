module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.box12134_12_gram224

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_12_gram33 : Tree 12 := .split 0 0x0 9 10 (117589355706549) box12134_12_gram34 box12134_12_gram79
private theorem box12134_12_gram33_checked : box12134_12_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram33_run box12134_12_gram33_left_eq box12134_12_gram33_right_eq box12134_12_gram34_checked box12134_12_gram79_checked

def box12134_12_gram1 : Tree 12 := .split 0 0x0 3 10 (-117589355706549) box12134_12_gram2 box12134_12_gram33
private theorem box12134_12_gram1_checked : box12134_12_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram1_run box12134_12_gram1_left_eq box12134_12_gram1_right_eq box12134_12_gram2_checked box12134_12_gram33_checked

def box12134_12_gram149 : Tree 12 := .split 0 0x0 3 9 (163089952817594) box12134_12_gram150 box12134_12_gram181
private theorem box12134_12_gram149_checked : box12134_12_gram149.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram148_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram149_run box12134_12_gram149_left_eq box12134_12_gram149_right_eq box12134_12_gram150_checked box12134_12_gram181_checked

def box12134_12_gram148 : Tree 12 := .split 0 0x0 9 10 (117589355706549) box12134_12_gram149 box12134_12_gram224
private theorem box12134_12_gram148_checked : box12134_12_gram148.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram148_run box12134_12_gram148_left_eq box12134_12_gram148_right_eq box12134_12_gram149_checked box12134_12_gram224_checked

def box12134_12_gram112 : Tree 12 := .split 0 0x0 3 10 (-117589355706549) box12134_12_gram113 box12134_12_gram148
private theorem box12134_12_gram112_checked : box12134_12_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram112_run box12134_12_gram112_left_eq box12134_12_gram112_right_eq box12134_12_gram113_checked box12134_12_gram148_checked

def box12134_12_gram0 : Tree 12 := .split 15 0xb89565b22130321095b840312130321096b586b592b5b765437121303210 3 9 (117589355706549) box12134_12_gram1 box12134_12_gram112
private theorem box12134_12_gram0_checked : box12134_12_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_start = true :=
  Tree.checkToFrom_split_eq box12134_12_gram0_run box12134_12_gram0_left_eq box12134_12_gram0_right_eq box12134_12_gram1_checked box12134_12_gram112_checked

def box12134_12 : CoherenceTree 12 := .box box12134_12_gram0

theorem box12134_12_checked : box12134_12.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12134_12_gram0)
    box12134_12_start_eq box12134_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
