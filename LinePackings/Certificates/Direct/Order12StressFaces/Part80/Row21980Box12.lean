module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Box12.box21980_12_gram60

/-! # Gram checks for row 21980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21980_12_gram2 : Tree 12 := .split 17 0x32102153532150213210215332102153543153212153532143212153a14232515321 1 6 (-126288879915361) box21980_12_gram3 box21980_12_gram6
private theorem box21980_12_gram2_checked : box21980_12_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram2_run box21980_12_gram2_left_eq box21980_12_gram2_right_eq box21980_12_gram3_checked box21980_12_gram6_checked

def box21980_12_gram33 : Tree 12 := .split 0 0x0 1 6 (-107617713198251) box21980_12_gram34 box21980_12_gram41
private theorem box21980_12_gram33_checked : box21980_12_gram33.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram33_run box21980_12_gram33_left_eq box21980_12_gram33_right_eq box21980_12_gram34_checked box21980_12_gram41_checked

def box21980_12_gram31 : Tree 12 := .split 6 0x543243212130321021303210 1 6 (-121084049135060) box21980_12_gram32 box21980_12_gram33
private theorem box21980_12_gram31_checked : box21980_12_gram31.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_12_gram31_run box21980_12_gram31_left_eq box21980_12_gram31_right_eq box21980_12_gram32_checked box21980_12_gram33_checked

def box21980_12_gram1 : Tree 12 := .split 3 0x213032102130 1 2 (88202709894933) box21980_12_gram2 box21980_12_gram31
private theorem box21980_12_gram1_checked : box21980_12_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_12_gram1_run box21980_12_gram1_left_eq box21980_12_gram1_right_eq box21980_12_gram2_checked box21980_12_gram31_checked

def box21980_12_gram0 : Tree 12 := .split 3 0x618521856581 1 6 (-94151377261441) box21980_12_gram1 box21980_12_gram60
private theorem box21980_12_gram0_checked : box21980_12_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_12_start = true :=
  Tree.checkToFrom_split_eq box21980_12_gram0_run box21980_12_gram0_left_eq box21980_12_gram0_right_eq box21980_12_gram1_checked box21980_12_gram60_checked

def box21980_12 : CoherenceTree 12 := .box box21980_12_gram0

theorem box21980_12_checked : box21980_12.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21980_12_gram0)
    box21980_12_start_eq box21980_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
