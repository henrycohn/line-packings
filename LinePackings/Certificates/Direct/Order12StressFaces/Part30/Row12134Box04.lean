module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.box12134_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.box12134_4_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.box12134_4_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.box12134_4_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.box12134_4_gram176

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_4_gram1 : Tree 12 := .split 1 0xb398 3 10 (-111770001300544) box12134_4_gram2 box12134_4_gram39
private theorem box12134_4_gram1_checked : box12134_4_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram1_run box12134_4_gram1_left_eq box12134_4_gram1_right_eq box12134_4_gram2_checked box12134_4_gram39_checked

def box12134_4_gram126 : Tree 12 := .split 0 0x0 9 10 (111770001300543) box12134_4_gram127 box12134_4_gram176
private theorem box12134_4_gram126_checked : box12134_4_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram126_run box12134_4_gram126_left_eq box12134_4_gram126_right_eq box12134_4_gram127_checked box12134_4_gram176_checked

def box12134_4_gram94 : Tree 12 := .split 0 0x0 3 10 (-111770001300544) box12134_4_gram95 box12134_4_gram126
private theorem box12134_4_gram94_checked : box12134_4_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram94_run box12134_4_gram94_left_eq box12134_4_gram94_right_eq box12134_4_gram95_checked box12134_4_gram126_checked

def box12134_4_gram0 : Tree 12 := .split 10 0x321021303210213032102130321095b892b5b765 3 9 (111770001300543) box12134_4_gram1 box12134_4_gram94
private theorem box12134_4_gram0_checked : box12134_4_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_start = true :=
  Tree.checkToFrom_split_eq box12134_4_gram0_run box12134_4_gram0_left_eq box12134_4_gram0_right_eq box12134_4_gram1_checked box12134_4_gram94_checked

def box12134_4 : CoherenceTree 12 := .box box12134_4_gram0

theorem box12134_4_checked : box12134_4.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12134_4_gram0)
    box12134_4_start_eq box12134_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
