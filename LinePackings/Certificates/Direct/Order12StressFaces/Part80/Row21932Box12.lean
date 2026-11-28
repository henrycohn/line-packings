module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.box21932_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.box21932_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.box21932_12_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.box21932_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.box21932_12_gram64

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21932_12_gram14 : Tree 12 := .split 13 0x3210215353213210215332102153532132102153703232515321 2 4 (-86522636882455) box21932_12_gram15 box21932_12_gram26
private theorem box21932_12_gram14_checked : box21932_12_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram14_run box21932_12_gram14_left_eq box21932_12_gram14_right_eq box21932_12_gram15_checked box21932_12_gram26_checked

def box21932_12_gram13 : Tree 12 := .split 0 0x0 1 2 (86088202525086) box21932_12_gram14 box21932_12_gram41
private theorem box21932_12_gram13_checked : box21932_12_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram13_run box21932_12_gram13_left_eq box21932_12_gram13_right_eq box21932_12_gram14_checked box21932_12_gram41_checked

def box21932_12_gram12 : Tree 12 := .split 0 0x0 2 4 (-66544478416456) box21932_12_gram13 box21932_12_gram64
private theorem box21932_12_gram12_checked : box21932_12_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram12_run box21932_12_gram12_left_eq box21932_12_gram12_right_eq box21932_12_gram13_checked box21932_12_gram64_checked

def box21932_12_gram0 : Tree 12 := .split 9 0x215321303210215353714371325185312130 2 4 (-106500795348453) box21932_12_gram1 box21932_12_gram12
private theorem box21932_12_gram0_checked : box21932_12_gram0.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_start = true :=
  Tree.checkToFrom_split_eq box21932_12_gram0_run box21932_12_gram0_left_eq box21932_12_gram0_right_eq box21932_12_gram1_checked box21932_12_gram12_checked

def box21932_12 : CoherenceTree 12 := .box box21932_12_gram0

theorem box21932_12_checked : box21932_12.withAngles row21932Pattern row21932Orientation.signs row21932Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21932Pattern) (s := row21932Orientation.signs) (cuts := row21932Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21932_12_gram0)
    box21932_12_start_eq box21932_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
