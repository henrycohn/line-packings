module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.box12134_13_gram218

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_13_gram33 : Tree 12 := .split 0 0x0 9 10 (118321138968950) box12134_13_gram34 box12134_13_gram77
private theorem box12134_13_gram33_checked : box12134_13_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram33_run box12134_13_gram33_left_eq box12134_13_gram33_right_eq box12134_13_gram34_checked box12134_13_gram77_checked

def box12134_13_gram1 : Tree 12 := .split 0 0x0 3 10 (-118321138968951) box12134_13_gram2 box12134_13_gram33
private theorem box12134_13_gram1_checked : box12134_13_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram1_run box12134_13_gram1_left_eq box12134_13_gram1_right_eq box12134_13_gram2_checked box12134_13_gram33_checked

def box12134_13_gram141 : Tree 12 := .split 0 0x0 3 9 (163640562402261) box12134_13_gram142 box12134_13_gram177
private theorem box12134_13_gram141_checked : box12134_13_gram141.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram141_run box12134_13_gram141_left_eq box12134_13_gram141_right_eq box12134_13_gram142_checked box12134_13_gram177_checked

def box12134_13_gram140 : Tree 12 := .split 0 0x0 9 10 (118321138968950) box12134_13_gram141 box12134_13_gram218
private theorem box12134_13_gram140_checked : box12134_13_gram140.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram140_run box12134_13_gram140_left_eq box12134_13_gram140_right_eq box12134_13_gram141_checked box12134_13_gram218_checked

def box12134_13_gram110 : Tree 12 := .split 0 0x0 3 10 (-118321138968951) box12134_13_gram111 box12134_13_gram140
private theorem box12134_13_gram110_checked : box12134_13_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram110_run box12134_13_gram110_left_eq box12134_13_gram110_right_eq box12134_13_gram111_checked box12134_13_gram140_checked

def box12134_13_gram0 : Tree 12 := .split 15 0x321021303210b895213032102130321095b865b2213096b586b592b5b765 3 9 (118321138968950) box12134_13_gram1 box12134_13_gram110
private theorem box12134_13_gram0_checked : box12134_13_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_start = true :=
  Tree.checkToFrom_split_eq box12134_13_gram0_run box12134_13_gram0_left_eq box12134_13_gram0_right_eq box12134_13_gram1_checked box12134_13_gram110_checked

def box12134_13 : CoherenceTree 12 := .box box12134_13_gram0

theorem box12134_13_checked : box12134_13.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12134_13_gram0)
    box12134_13_start_eq box12134_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
