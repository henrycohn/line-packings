module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.box26365_15_gram200

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_15_gram23 : Tree 12 := .split 0 0x0 2 4 (-120865473948360) box26365_15_gram24 box26365_15_gram35
private theorem box26365_15_gram23_checked : box26365_15_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram23_run box26365_15_gram23_left_eq box26365_15_gram23_right_eq box26365_15_gram24_checked box26365_15_gram35_checked

def box26365_15_gram5 : Tree 12 := .split 0 0x0 2 9 (-187221046937460) box26365_15_gram6 box26365_15_gram23
private theorem box26365_15_gram5_checked : box26365_15_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram5_run box26365_15_gram5_left_eq box26365_15_gram5_right_eq box26365_15_gram6_checked box26365_15_gram23_checked

def box26365_15_gram3 : Tree 12 := .split 0 0x0 2 4 (-135491390134217) box26365_15_gram4 box26365_15_gram5
private theorem box26365_15_gram3_checked : box26365_15_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram3_run box26365_15_gram3_left_eq box26365_15_gram3_right_eq box26365_15_gram4_checked box26365_15_gram5_checked

def box26365_15_gram77 : Tree 12 := .split 0 0x0 2 9 (-153504330869491) box26365_15_gram78 box26365_15_gram101
private theorem box26365_15_gram77_checked : box26365_15_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram77_run box26365_15_gram77_left_eq box26365_15_gram77_right_eq box26365_15_gram78_checked box26365_15_gram101_checked

def box26365_15_gram61 : Tree 12 := .split 1 0xa297 2 4 (-120865473948360) box26365_15_gram62 box26365_15_gram77
private theorem box26365_15_gram61_checked : box26365_15_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram61_run box26365_15_gram61_left_eq box26365_15_gram61_right_eq box26365_15_gram62_checked box26365_15_gram77_checked

def box26365_15_gram60 : Tree 12 := .split 0 0x0 2 9 (-142265425513501) box26365_15_gram61 box26365_15_gram130
private theorem box26365_15_gram60_checked : box26365_15_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram60_run box26365_15_gram60_left_eq box26365_15_gram60_right_eq box26365_15_gram61_checked box26365_15_gram130_checked

def box26365_15_gram58 : Tree 12 := .split 0 0x0 2 4 (-135491390134217) box26365_15_gram59 box26365_15_gram60
private theorem box26365_15_gram58_checked : box26365_15_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram58_run box26365_15_gram58_left_eq box26365_15_gram58_right_eq box26365_15_gram59_checked box26365_15_gram60_checked

def box26365_15_gram2 : Tree 12 := .split 4 0x8043843232402140 2 9 (-164743236225480) box26365_15_gram3 box26365_15_gram58
private theorem box26365_15_gram2_checked : box26365_15_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram2_run box26365_15_gram2_left_eq box26365_15_gram2_right_eq box26365_15_gram3_checked box26365_15_gram58_checked

def box26365_15_gram1 : Tree 12 := .split 0 0x0 2 4 (-106239557762503) box26365_15_gram2 box26365_15_gram157
private theorem box26365_15_gram1_checked : box26365_15_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram1_run box26365_15_gram1_left_eq box26365_15_gram1_right_eq box26365_15_gram2_checked box26365_15_gram157_checked

def box26365_15_gram0 : Tree 12 := .split 15 0x3280964096a4a39454939043b3827382b0826081a2615261806185318460 2 9 (-119787614801521) box26365_15_gram1 box26365_15_gram200
private theorem box26365_15_gram0_checked : box26365_15_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_start = true :=
  Tree.checkToFrom_split_eq box26365_15_gram0_run box26365_15_gram0_left_eq box26365_15_gram0_right_eq box26365_15_gram1_checked box26365_15_gram200_checked

def box26365_15 : CoherenceTree 12 := .box box26365_15_gram0

theorem box26365_15_checked : box26365_15.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26365_15_gram0)
    box26365_15_start_eq box26365_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
