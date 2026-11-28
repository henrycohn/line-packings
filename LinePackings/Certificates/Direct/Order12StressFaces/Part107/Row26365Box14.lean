module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.box26365_14_gram166

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_14_gram25 : Tree 12 := .split 0 0x0 2 4 (-121637103537784) box26365_14_gram26 box26365_14_gram37
private theorem box26365_14_gram25_checked : box26365_14_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram25_run box26365_14_gram25_left_eq box26365_14_gram25_right_eq box26365_14_gram26_checked box26365_14_gram37_checked

def box26365_14_gram5 : Tree 12 := .split 0 0x0 2 9 (-186760539307032) box26365_14_gram6 box26365_14_gram25
private theorem box26365_14_gram5_checked : box26365_14_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram5_run box26365_14_gram5_left_eq box26365_14_gram5_right_eq box26365_14_gram6_checked box26365_14_gram25_checked

def box26365_14_gram3 : Tree 12 := .split 0 0x0 2 4 (-136631600070859) box26365_14_gram4 box26365_14_gram5
private theorem box26365_14_gram3_checked : box26365_14_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram3_run box26365_14_gram3_left_eq box26365_14_gram3_right_eq box26365_14_gram4_checked box26365_14_gram5_checked

def box26365_14_gram59 : Tree 12 := .split 0 0x0 2 4 (-121637103537784) box26365_14_gram60 box26365_14_gram73
private theorem box26365_14_gram59_checked : box26365_14_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram59_run box26365_14_gram59_left_eq box26365_14_gram59_right_eq box26365_14_gram60_checked box26365_14_gram73_checked

def box26365_14_gram58 : Tree 12 := .split 0 0x0 2 9 (-141622774436083) box26365_14_gram59 box26365_14_gram108
private theorem box26365_14_gram58_checked : box26365_14_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram58_run box26365_14_gram58_left_eq box26365_14_gram58_right_eq box26365_14_gram59_checked box26365_14_gram108_checked

def box26365_14_gram56 : Tree 12 := .split 0 0x0 2 4 (-136631600070859) box26365_14_gram57 box26365_14_gram58
private theorem box26365_14_gram56_checked : box26365_14_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram56_run box26365_14_gram56_left_eq box26365_14_gram56_right_eq box26365_14_gram57_checked box26365_14_gram58_checked

def box26365_14_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-164191656871557) box26365_14_gram3 box26365_14_gram56
private theorem box26365_14_gram2_checked : box26365_14_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram2_run box26365_14_gram2_left_eq box26365_14_gram2_right_eq box26365_14_gram3_checked box26365_14_gram56_checked

def box26365_14_gram1 : Tree 12 := .split 0 0x0 2 4 (-106642607004708) box26365_14_gram2 box26365_14_gram131
private theorem box26365_14_gram1_checked : box26365_14_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram1_run box26365_14_gram1_left_eq box26365_14_gram1_right_eq box26365_14_gram2_checked box26365_14_gram131_checked

def box26365_14_gram0 : Tree 12 := .split 13 0x32809640a39454939043b38273826081a2615261806185318460 2 9 (-119053892000608) box26365_14_gram1 box26365_14_gram166
private theorem box26365_14_gram0_checked : box26365_14_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_start = true :=
  Tree.checkToFrom_split_eq box26365_14_gram0_run box26365_14_gram0_left_eq box26365_14_gram0_right_eq box26365_14_gram1_checked box26365_14_gram166_checked

def box26365_14 : CoherenceTree 12 := .box box26365_14_gram0

theorem box26365_14_checked : box26365_14.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26365_14_gram0)
    box26365_14_start_eq box26365_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
