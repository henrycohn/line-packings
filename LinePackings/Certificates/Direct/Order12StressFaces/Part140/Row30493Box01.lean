module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box01.box30493_1_gram104

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_1_gram40 : Tree 12 := .split 0 0x0 2 3 (85872992000666) box30493_1_gram41 box30493_1_gram62
private theorem box30493_1_gram40_checked : box30493_1_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram40_run box30493_1_gram40_left_eq box30493_1_gram40_right_eq box30493_1_gram41_checked box30493_1_gram62_checked

def box30493_1_gram34 : Tree 12 := .split 0 0x0 2 3 (62142239410324) box30493_1_gram35 box30493_1_gram40
private theorem box30493_1_gram34_checked : box30493_1_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram34_run box30493_1_gram34_left_eq box30493_1_gram34_right_eq box30493_1_gram35_checked box30493_1_gram40_checked

def box30493_1_gram85 : Tree 12 := .split 2 0x50733120 2 3 (85872992000666) box30493_1_gram86 box30493_1_gram93
private theorem box30493_1_gram85_checked : box30493_1_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram83_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram85_run box30493_1_gram85_left_eq box30493_1_gram85_right_eq box30493_1_gram86_checked box30493_1_gram93_checked

def box30493_1_gram83 : Tree 12 := .split 1 0xb375 2 3 (62142239410324) box30493_1_gram84 box30493_1_gram85
private theorem box30493_1_gram83_checked : box30493_1_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram83_run box30493_1_gram83_left_eq box30493_1_gram83_right_eq box30493_1_gram84_checked box30493_1_gram85_checked

def box30493_1_gram33 : Tree 12 := .split 0 0x0 3 5 (-62142239410325) box30493_1_gram34 box30493_1_gram83
private theorem box30493_1_gram33_checked : box30493_1_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_1_gram33_run box30493_1_gram33_left_eq box30493_1_gram33_right_eq box30493_1_gram34_checked box30493_1_gram83_checked

def box30493_1_gram1 : Tree 12 := .split 2 0xb0727032 3 5 (-109603744591010) box30493_1_gram2 box30493_1_gram33
private theorem box30493_1_gram1_checked : box30493_1_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_1_gram1_run box30493_1_gram1_left_eq box30493_1_gram1_right_eq box30493_1_gram2_checked box30493_1_gram33_checked

def box30493_1_gram0 : Tree 12 := .split 4 0xb275b16550612160 2 3 (109603744591009) box30493_1_gram1 box30493_1_gram104
private theorem box30493_1_gram0_checked : box30493_1_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_1_start = true :=
  Tree.checkToFrom_split_eq box30493_1_gram0_run box30493_1_gram0_left_eq box30493_1_gram0_right_eq box30493_1_gram1_checked box30493_1_gram104_checked

def box30493_1 : CoherenceTree 12 := .box box30493_1_gram0

theorem box30493_1_checked : box30493_1.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30493_1_gram0)
    box30493_1_start_eq box30493_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
