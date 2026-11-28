module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram1
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram102
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram171
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram213
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram259
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.box36653_1_gram284

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_1_gram101 : Tree 11 := .split 0 0x0 5 8 (-91405350363414) box36653_1_gram102 box36653_1_gram171
private theorem box36653_1_gram101_checked : box36653_1_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram100_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram101_run box36653_1_gram101_left_eq box36653_1_gram101_right_eq box36653_1_gram102_checked box36653_1_gram171_checked

def box36653_1_gram258 : Tree 11 := .split 0 0x0 0 5 (143241407212878) box36653_1_gram259 box36653_1_gram284
private theorem box36653_1_gram258_checked : box36653_1_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram212_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram258_run box36653_1_gram258_left_eq box36653_1_gram258_right_eq box36653_1_gram259_checked box36653_1_gram284_checked

def box36653_1_gram212 : Tree 11 := .split 0 0x0 5 8 (-91405350363414) box36653_1_gram213 box36653_1_gram258
private theorem box36653_1_gram212_checked : box36653_1_gram212.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram100_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram212_run box36653_1_gram212_left_eq box36653_1_gram212_right_eq box36653_1_gram213_checked box36653_1_gram258_checked

def box36653_1_gram100 : Tree 11 := .split 1 0x4051 0 8 (91405350363414) box36653_1_gram101 box36653_1_gram212
private theorem box36653_1_gram100_checked : box36653_1_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram100_run box36653_1_gram100_left_eq box36653_1_gram100_right_eq box36653_1_gram101_checked box36653_1_gram212_checked

def box36653_1_gram0 : Tree 11 := .split 1 0x54a1 0 5 (91405350363414) box36653_1_gram1 box36653_1_gram100
private theorem box36653_1_gram0_checked : box36653_1_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_start = true :=
  Tree.checkToFrom_split_eq box36653_1_gram0_run box36653_1_gram0_left_eq box36653_1_gram0_right_eq box36653_1_gram1_checked box36653_1_gram100_checked

def box36653_1 : CoherenceTree 11 := .box box36653_1_gram0

theorem box36653_1_checked : box36653_1.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box36653_1_gram0)
    box36653_1_start_eq box36653_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
