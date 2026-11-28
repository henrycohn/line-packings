module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram200
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram327
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.box27034_4_gram406

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_4_gram7 : Tree 12 := .split 0 0x0 4 6 (-111770001300544) box27034_4_gram8 box27034_4_gram69
private theorem box27034_4_gram7_checked : box27034_4_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram7_run box27034_4_gram7_left_eq box27034_4_gram7_right_eq box27034_4_gram8_checked box27034_4_gram69_checked

def box27034_4_gram1 : Tree 12 := .split 0 0x0 0 11 (-79364211019522) box27034_4_gram2 box27034_4_gram7
private theorem box27034_4_gram1_checked : box27034_4_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram1_run box27034_4_gram1_left_eq box27034_4_gram1_right_eq box27034_4_gram2_checked box27034_4_gram7_checked

def box27034_4_gram199 : Tree 12 := .split 1 0x6120 4 6 (-111770001300544) box27034_4_gram200 box27034_4_gram275
private theorem box27034_4_gram199_checked : box27034_4_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram109_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram199_run box27034_4_gram199_left_eq box27034_4_gram199_right_eq box27034_4_gram200_checked box27034_4_gram275_checked

def box27034_4_gram109 : Tree 12 := .split 0 0x0 0 6 (111770001300543) box27034_4_gram110 box27034_4_gram199
private theorem box27034_4_gram109_checked : box27034_4_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram108_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram109_run box27034_4_gram109_left_eq box27034_4_gram109_right_eq box27034_4_gram110_checked box27034_4_gram199_checked

def box27034_4_gram326 : Tree 12 := .split 0 0x0 0 6 (111770001300543) box27034_4_gram327 box27034_4_gram406
private theorem box27034_4_gram326_checked : box27034_4_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram108_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram326_run box27034_4_gram326_left_eq box27034_4_gram326_right_eq box27034_4_gram327_checked box27034_4_gram406_checked

def box27034_4_gram108 : Tree 12 := .split 0 0x0 0 11 (110635304775610) box27034_4_gram109 box27034_4_gram326
private theorem box27034_4_gram108_checked : box27034_4_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram108_run box27034_4_gram108_left_eq box27034_4_gram108_right_eq box27034_4_gram109_checked box27034_4_gram326_checked

def box27034_4_gram0 : Tree 12 := .split 7 0x4210321021303210213032102130 0 11 (15635546878044) box27034_4_gram1 box27034_4_gram108
private theorem box27034_4_gram0_checked : box27034_4_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_start = true :=
  Tree.checkToFrom_split_eq box27034_4_gram0_run box27034_4_gram0_left_eq box27034_4_gram0_right_eq box27034_4_gram1_checked box27034_4_gram108_checked

def box27034_4 : CoherenceTree 12 := .box box27034_4_gram0

theorem box27034_4_checked : box27034_4.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27034_4_gram0)
    box27034_4_start_eq box27034_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
