module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.box17156_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.box17156_12_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.box17156_12_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.box17156_12_gram56

/-! # Gram checks for row 17156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17156_12_gram2 : Tree 12 := .split 0 0x0 1 6 (-164106066822922) box17156_12_gram3 box17156_12_gram12
private theorem box17156_12_gram2_checked : box17156_12_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram2_run box17156_12_gram2_left_eq box17156_12_gram2_right_eq box17156_12_gram3_checked box17156_12_gram12_checked

def box17156_12_gram1 : Tree 12 := .split 0 0x0 1 2 (77126410372596) box17156_12_gram2 box17156_12_gram47
private theorem box17156_12_gram1_checked : box17156_12_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram1_run box17156_12_gram1_left_eq box17156_12_gram1_right_eq box17156_12_gram2_checked box17156_12_gram47_checked

def box17156_12_gram0 : Tree 12 := .split 2 0x92757352 1 6 (-119621583717204) box17156_12_gram1 box17156_12_gram56
private theorem box17156_12_gram0_checked : box17156_12_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_start = true :=
  Tree.checkToFrom_split_eq box17156_12_gram0_run box17156_12_gram0_left_eq box17156_12_gram0_right_eq box17156_12_gram1_checked box17156_12_gram56_checked

def box17156_12 : CoherenceTree 12 := .box box17156_12_gram0

theorem box17156_12_checked : box17156_12.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box17156_12_gram0)
    box17156_12_start_eq box17156_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
