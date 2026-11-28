module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box12.box23973_12_gram38

/-! # Gram checks for row 23973 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23973_12_gram9 : Tree 12 := .split 0 0x0 1 2 (82049989736769) box23973_12_gram10 box23973_12_gram13
private theorem box23973_12_gram9_checked : box23973_12_gram9.checkToFrom row23973Orientation.signs (fun _ => false) box23973_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box23973_12_gram9_run box23973_12_gram9_left_eq box23973_12_gram9_right_eq box23973_12_gram10_checked box23973_12_gram13_checked

def box23973_12_gram28 : Tree 12 := .split 10 0xb781324071204253405143215021213032404253 0 7 (196068057617179) box23973_12_gram29 box23973_12_gram38
private theorem box23973_12_gram28_checked : box23973_12_gram28.checkToFrom row23973Orientation.signs (fun _ => false) box23973_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box23973_12_gram28_run box23973_12_gram28_left_eq box23973_12_gram28_right_eq box23973_12_gram29_checked box23973_12_gram38_checked

def box23973_12_gram22 : Tree 12 := .split 0 0x0 1 2 (82049989736769) box23973_12_gram23 box23973_12_gram28
private theorem box23973_12_gram22_checked : box23973_12_gram22.checkToFrom row23973Orientation.signs (fun _ => false) box23973_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box23973_12_gram22_run box23973_12_gram22_left_eq box23973_12_gram22_right_eq box23973_12_gram23_checked box23973_12_gram28_checked

def box23973_12_gram8 : Tree 12 := .split 0 0x0 0 7 (183545565305718) box23973_12_gram9 box23973_12_gram22
private theorem box23973_12_gram8_checked : box23973_12_gram8.checkToFrom row23973Orientation.signs (fun _ => false) box23973_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23973_12_gram8_run box23973_12_gram8_left_eq box23973_12_gram8_right_eq box23973_12_gram9_checked box23973_12_gram22_checked

def box23973_12_gram0 : Tree 12 := .split 16 0x324042534051432150212130324042534321213032104251b041214021303210 0 7 (158500580682796) box23973_12_gram1 box23973_12_gram8
private theorem box23973_12_gram0_checked : box23973_12_gram0.checkToFrom row23973Orientation.signs (fun _ => false) box23973_12_start = true :=
  Tree.checkToFrom_split_eq box23973_12_gram0_run box23973_12_gram0_left_eq box23973_12_gram0_right_eq box23973_12_gram1_checked box23973_12_gram8_checked

def box23973_12 : CoherenceTree 12 := .box box23973_12_gram0

theorem box23973_12_checked : box23973_12.withAngles row23973Pattern row23973Orientation.signs row23973Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23973Pattern) (s := row23973Orientation.signs) (cuts := row23973Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23973_12_gram0)
    box23973_12_start_eq box23973_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
