module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.box21995_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.box21995_1_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.box21995_1_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.box21995_1_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.box21995_1_gram34

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_1_gram9 : Tree 12 := .split 0 0x0 1 11 (85872992000666) box21995_1_gram10 box21995_1_gram21
private theorem box21995_1_gram9_checked : box21995_1_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram9_run box21995_1_gram9_left_eq box21995_1_gram9_right_eq box21995_1_gram10_checked box21995_1_gram21_checked

def box21995_1_gram7 : Tree 12 := .split 0 0x0 0 5 (161330786046403) box21995_1_gram8 box21995_1_gram9
private theorem box21995_1_gram7_checked : box21995_1_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram7_run box21995_1_gram7_left_eq box21995_1_gram7_right_eq box21995_1_gram8_checked box21995_1_gram9_checked

def box21995_1_gram1 : Tree 12 := .split 18 0x502121303210718521537532321073857532213032102153213032102153213032102153 1 11 (62142239410324) box21995_1_gram2 box21995_1_gram7
private theorem box21995_1_gram1_checked : box21995_1_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram1_run box21995_1_gram1_left_eq box21995_1_gram1_right_eq box21995_1_gram2_checked box21995_1_gram7_checked

def box21995_1_gram0 : Tree 12 := .split 10 0x8051502121303210718321303210738594602130 1 11 (109603744591009) box21995_1_gram1 box21995_1_gram34
private theorem box21995_1_gram0_checked : box21995_1_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_start = true :=
  Tree.checkToFrom_split_eq box21995_1_gram0_run box21995_1_gram0_left_eq box21995_1_gram0_right_eq box21995_1_gram1_checked box21995_1_gram34_checked

def box21995_1 : CoherenceTree 12 := .box box21995_1_gram0

theorem box21995_1_checked : box21995_1.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21995_1_gram0)
    box21995_1_start_eq box21995_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
