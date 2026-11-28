module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.box12077_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.box12077_14_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.box12077_14_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.box12077_14_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box14.box12077_14_gram98

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12077_14_gram21 : Tree 12 := .split 0 0x0 10 11 (-164191656871557) box12077_14_gram22 box12077_14_gram71
private theorem box12077_14_gram21_checked : box12077_14_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram21_run box12077_14_gram21_left_eq box12077_14_gram21_right_eq box12077_14_gram22_checked box12077_14_gram71_checked

def box12077_14_gram1 : Tree 12 := .split 1 0xa3b7 8 10 (-115280204358798) box12077_14_gram2 box12077_14_gram21
private theorem box12077_14_gram1_checked : box12077_14_gram1.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12077_14_gram1_run box12077_14_gram1_left_eq box12077_14_gram1_right_eq box12077_14_gram2_checked box12077_14_gram21_checked

def box12077_14_gram92 : Tree 12 := .split 1 0xa8b9 8 10 (-108397485035406) box12077_14_gram93 box12077_14_gram98
private theorem box12077_14_gram92_checked : box12077_14_gram92.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_14_gram92_run box12077_14_gram92_left_eq box12077_14_gram92_right_eq box12077_14_gram93_checked box12077_14_gram98_checked

def box12077_14_gram0 : Tree 12 := .split 17 0x613021306032326082b993b853b8b598b3964296a8958295b083b263726365926032 10 11 (-119053892000608) box12077_14_gram1 box12077_14_gram92
private theorem box12077_14_gram0_checked : box12077_14_gram0.checkToFrom row12077Orientation.signs (fun _ => false) box12077_14_start = true :=
  Tree.checkToFrom_split_eq box12077_14_gram0_run box12077_14_gram0_left_eq box12077_14_gram0_right_eq box12077_14_gram1_checked box12077_14_gram92_checked

def box12077_14 : CoherenceTree 12 := .box box12077_14_gram0

theorem box12077_14_checked : box12077_14.withAngles row12077Pattern row12077Orientation.signs row12077Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12077Pattern) (s := row12077Orientation.signs) (cuts := row12077Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12077_14_gram0)
    box12077_14_start_eq box12077_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
