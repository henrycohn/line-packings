module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.box27924_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.box27924_12_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.box27924_12_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.box27924_12_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.box27924_12_gram70

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_12_gram16 : Tree 12 := .split 1 0x8271 3 7 (63922389553634) box27924_12_gram17 box27924_12_gram46
private theorem box27924_12_gram16_checked : box27924_12_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram16_run box27924_12_gram16_left_eq box27924_12_gram16_right_eq box27924_12_gram17_checked box27924_12_gram46_checked

def box27924_12_gram15 : Tree 12 := .split 0 0x0 1 7 (-69767194892299) box27924_12_gram16 box27924_12_gram69
private theorem box27924_12_gram15_checked : box27924_12_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_12_gram15_run box27924_12_gram15_left_eq box27924_12_gram15_right_eq box27924_12_gram16_checked box27924_12_gram69_checked

def box27924_12_gram14 : Tree 12 := .split 0 0x0 3 7 (101256617622810) box27924_12_gram15 box27924_12_gram70
private theorem box27924_12_gram14_checked : box27924_12_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_12_gram14_run box27924_12_gram14_left_eq box27924_12_gram14_right_eq box27924_12_gram15_checked box27924_12_gram70_checked

def box27924_12_gram0 : Tree 12 := .split 5 0x32107398a184b0932150 1 7 (-112946228300140) box27924_12_gram1 box27924_12_gram14
private theorem box27924_12_gram0_checked : box27924_12_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_start = true :=
  Tree.checkToFrom_split_eq box27924_12_gram0_run box27924_12_gram0_left_eq box27924_12_gram0_right_eq box27924_12_gram1_checked box27924_12_gram14_checked

def box27924_12 : CoherenceTree 12 := .box box27924_12_gram0

theorem box27924_12_checked : box27924_12.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27924_12_gram0)
    box27924_12_start_eq box27924_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
