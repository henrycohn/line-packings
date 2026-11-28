module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram2
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram43
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram129
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram164
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram220
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram237
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram285
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram343
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.box36653_5_gram382

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36653_5_gram1 : Tree 11 := .split 0 0x0 0 8 (94653691289030) box36653_5_gram2 box36653_5_gram43
private theorem box36653_5_gram1_checked : box36653_5_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram1_run box36653_5_gram1_left_eq box36653_5_gram1_right_eq box36653_5_gram2_checked box36653_5_gram43_checked

def box36653_5_gram128 : Tree 11 := .split 0 0x0 0 5 (145725307807677) box36653_5_gram129 box36653_5_gram164
private theorem box36653_5_gram128_checked : box36653_5_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram128_run box36653_5_gram128_left_eq box36653_5_gram128_right_eq box36653_5_gram129_checked box36653_5_gram164_checked

def box36653_5_gram219 : Tree 11 := .split 0 0x0 0 5 (145725307807677) box36653_5_gram220 box36653_5_gram237
private theorem box36653_5_gram219_checked : box36653_5_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram219_run box36653_5_gram219_left_eq box36653_5_gram219_right_eq box36653_5_gram220_checked box36653_5_gram237_checked

def box36653_5_gram127 : Tree 11 := .split 0 0x0 5 8 (-94653691289030) box36653_5_gram128 box36653_5_gram219
private theorem box36653_5_gram127_checked : box36653_5_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram126_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram127_run box36653_5_gram127_left_eq box36653_5_gram127_right_eq box36653_5_gram128_checked box36653_5_gram219_checked

def box36653_5_gram342 : Tree 11 := .split 0 0x0 0 5 (145725307807677) box36653_5_gram343 box36653_5_gram382
private theorem box36653_5_gram342_checked : box36653_5_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram284_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram342_run box36653_5_gram342_left_eq box36653_5_gram342_right_eq box36653_5_gram343_checked box36653_5_gram382_checked

def box36653_5_gram284 : Tree 11 := .split 0 0x0 5 8 (-94653691289030) box36653_5_gram285 box36653_5_gram342
private theorem box36653_5_gram284_checked : box36653_5_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram126_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram284_run box36653_5_gram284_left_eq box36653_5_gram284_right_eq box36653_5_gram285_checked box36653_5_gram342_checked

def box36653_5_gram126 : Tree 11 := .split 1 0x4051 0 8 (94653691289030) box36653_5_gram127 box36653_5_gram284
private theorem box36653_5_gram126_checked : box36653_5_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram126_run box36653_5_gram126_left_eq box36653_5_gram126_right_eq box36653_5_gram127_checked box36653_5_gram284_checked

def box36653_5_gram0 : Tree 11 := .split 5 0x326074a9603254a13260 0 5 (94653691289030) box36653_5_gram1 box36653_5_gram126
private theorem box36653_5_gram0_checked : box36653_5_gram0.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_start = true :=
  Tree.checkToFrom_split_eq box36653_5_gram0_run box36653_5_gram0_left_eq box36653_5_gram0_right_eq box36653_5_gram1_checked box36653_5_gram126_checked

def box36653_5 : CoherenceTree 11 := .box box36653_5_gram0

theorem box36653_5_checked : box36653_5.withAngles row36653Pattern row36653Orientation.signs row36653Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36653Pattern) (s := row36653Orientation.signs) (cuts := row36653Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box36653_5_gram0)
    box36653_5_start_eq box36653_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
