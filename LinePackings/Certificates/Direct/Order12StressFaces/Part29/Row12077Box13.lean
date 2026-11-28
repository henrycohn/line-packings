module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.box12077_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.box12077_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.box12077_13_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.box12077_13_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.box12077_13_gram84

/-! # Gram checks for row 12077 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_13_gram20 : Tree 12 := .split 0 0x0 8 10 (-71446237879839) box12077_13_gram21 box12077_13_gram46
private theorem box12077_13_gram20_checked : box12077_13_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram20_run box12077_13_gram20_left_eq box12077_13_gram20_right_eq box12077_13_gram21_checked box12077_13_gram46_checked

def box12077_13_gram19 : Tree 12 := .split 0 0x0 10 11 (-163640562402262) box12077_13_gram20 box12077_13_gram65
private theorem box12077_13_gram19_checked : box12077_13_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram19_run box12077_13_gram19_left_eq box12077_13_gram19_right_eq box12077_13_gram20_checked box12077_13_gram65_checked

def box12077_13_gram1 : Tree 12 := .split 1 0xa3b7 8 10 (-115210183657350) box12077_13_gram2 box12077_13_gram19
private theorem box12077_13_gram1_checked : box12077_13_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram1_run box12077_13_gram1_left_eq box12077_13_gram1_right_eq box12077_13_gram2_checked box12077_13_gram19_checked

def box12077_13_gram0 : Tree 12 := .split 17 0x61302130326082b993b853b8b598b3964296a8958295b083b2637263659260323260 10 11 (-118321138968951) box12077_13_gram1 box12077_13_gram84
private theorem box12077_13_gram0_checked : box12077_13_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_start = true :=
  Tree.checkToFrom_split_eq box12077_13_gram0_run box12077_13_gram0_left_eq box12077_13_gram0_right_eq box12077_13_gram1_checked box12077_13_gram84_checked

def box12077_13 : CoherenceTree 12 := .box box12077_13_gram0

theorem box12077_13_checked : box12077_13.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12077_13_gram0)
    box12077_13_start_eq box12077_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
