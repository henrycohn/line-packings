module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.box21995_4_gram64

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_4_gram47 : Tree 12 := .split 0 0x0 1 11 (100036868628963) box21995_4_gram48 box21995_4_gram55
private theorem box21995_4_gram47_checked : box21995_4_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram47_run box21995_4_gram47_left_eq box21995_4_gram47_right_eq box21995_4_gram48_checked box21995_4_gram55_checked

def box21995_4_gram39 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box21995_4_gram40 box21995_4_gram47
private theorem box21995_4_gram39_checked : box21995_4_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram39_run box21995_4_gram39_left_eq box21995_4_gram39_right_eq box21995_4_gram40_checked box21995_4_gram47_checked

def box21995_4_gram13 : Tree 12 := .split 0 0x0 1 11 (88303735957384) box21995_4_gram14 box21995_4_gram39
private theorem box21995_4_gram13_checked : box21995_4_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram13_run box21995_4_gram13_left_eq box21995_4_gram13_right_eq box21995_4_gram14_checked box21995_4_gram39_checked

def box21995_4_gram11 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box21995_4_gram12 box21995_4_gram13
private theorem box21995_4_gram11_checked : box21995_4_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram11_run box21995_4_gram11_left_eq box21995_4_gram11_right_eq box21995_4_gram12_checked box21995_4_gram13_checked

def box21995_4_gram1 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021533210 1 11 (64837470614226) box21995_4_gram2 box21995_4_gram11
private theorem box21995_4_gram1_checked : box21995_4_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram1_run box21995_4_gram1_left_eq box21995_4_gram1_right_eq box21995_4_gram2_checked box21995_4_gram11_checked

def box21995_4_gram0 : Tree 12 := .split 9 0x718571838051502121303210738521539460 1 11 (111770001300543) box21995_4_gram1 box21995_4_gram64
private theorem box21995_4_gram0_checked : box21995_4_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_start = true :=
  Tree.checkToFrom_split_eq box21995_4_gram0_run box21995_4_gram0_left_eq box21995_4_gram0_right_eq box21995_4_gram1_checked box21995_4_gram64_checked

def box21995_4 : CoherenceTree 12 := .box box21995_4_gram0

theorem box21995_4_checked : box21995_4.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21995_4_gram0)
    box21995_4_start_eq box21995_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
