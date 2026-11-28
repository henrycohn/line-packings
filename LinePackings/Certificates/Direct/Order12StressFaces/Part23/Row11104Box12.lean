module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.box11104_12_gram76

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11104_12_gram3 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11104_12_gram4 box11104_12_gram23
private theorem box11104_12_gram3_checked : box11104_12_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram3_run box11104_12_gram3_left_eq box11104_12_gram3_right_eq box11104_12_gram4_checked box11104_12_gram23_checked

def box11104_12_gram35 : Tree 12 := .split 0 0x0 3 6 (90443563525372) box11104_12_gram36 box11104_12_gram55
private theorem box11104_12_gram35_checked : box11104_12_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram35_run box11104_12_gram35_left_eq box11104_12_gram35_right_eq box11104_12_gram36_checked box11104_12_gram55_checked

def box11104_12_gram34 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11104_12_gram35 box11104_12_gram70
private theorem box11104_12_gram34_checked : box11104_12_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram34_run box11104_12_gram34_left_eq box11104_12_gram34_right_eq box11104_12_gram35_checked box11104_12_gram70_checked

def box11104_12_gram2 : Tree 12 := .split 1 0x3210 3 6 (69158429511734) box11104_12_gram3 box11104_12_gram34
private theorem box11104_12_gram2_checked : box11104_12_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram2_run box11104_12_gram2_left_eq box11104_12_gram2_right_eq box11104_12_gram3_checked box11104_12_gram34_checked

def box11104_12_gram1 : Tree 12 := .split 0 0x0 3 4 (104622441789191) box11104_12_gram2 box11104_12_gram75
private theorem box11104_12_gram1_checked : box11104_12_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram1_run box11104_12_gram1_left_eq box11104_12_gram1_right_eq box11104_12_gram2_checked box11104_12_gram75_checked

def box11104_12_gram0 : Tree 12 := .split 3 0xa7b95142a042 3 6 (111728697539011) box11104_12_gram1 box11104_12_gram76
private theorem box11104_12_gram0_checked : box11104_12_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_start = true :=
  Tree.checkToFrom_split_eq box11104_12_gram0_run box11104_12_gram0_left_eq box11104_12_gram0_right_eq box11104_12_gram1_checked box11104_12_gram76_checked

def box11104_12 : CoherenceTree 12 := .box box11104_12_gram0

theorem box11104_12_checked : box11104_12.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11104_12_gram0)
    box11104_12_start_eq box11104_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
