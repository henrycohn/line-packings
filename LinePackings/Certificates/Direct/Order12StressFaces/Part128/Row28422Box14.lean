module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.box28422_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.box28422_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.box28422_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.box28422_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.box28422_14_gram62

/-! # Gram checks for row 28422 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box28422_14_gram38 : Tree 12 := .split 7 0x9781639071909781719097407120 4 7 (-73916127129659) box28422_14_gram39 box28422_14_gram62
private theorem box28422_14_gram38_checked : box28422_14_gram38.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram38_run box28422_14_gram38_left_eq box28422_14_gram38_right_eq box28422_14_gram39_checked box28422_14_gram62_checked

def box28422_14_gram30 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box28422_14_gram31 box28422_14_gram38
private theorem box28422_14_gram30_checked : box28422_14_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram30_run box28422_14_gram30_left_eq box28422_14_gram30_right_eq box28422_14_gram31_checked box28422_14_gram38_checked

def box28422_14_gram6 : Tree 12 := .split 0 0x0 4 7 (-119053892000608) box28422_14_gram7 box28422_14_gram30
private theorem box28422_14_gram6_checked : box28422_14_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram6_run box28422_14_gram6_left_eq box28422_14_gram6_right_eq box28422_14_gram7_checked box28422_14_gram30_checked

def box28422_14_gram0 : Tree 12 := .split 6 0x54a3a0439043953121303210 0 7 (119053892000608) box28422_14_gram1 box28422_14_gram6
private theorem box28422_14_gram0_checked : box28422_14_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_start = true :=
  Tree.checkToFrom_split_eq box28422_14_gram0_run box28422_14_gram0_left_eq box28422_14_gram0_right_eq box28422_14_gram1_checked box28422_14_gram6_checked

def box28422_14 : CoherenceTree 12 := .box box28422_14_gram0

theorem box28422_14_checked : box28422_14.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28422_14_gram0)
    box28422_14_start_eq box28422_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
