module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box15.box30336_15_gram42

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30336_15_gram8 : Tree 12 := .split 2 0xa6946487 4 7 (-93977199178330) box30336_15_gram9 box30336_15_gram16
private theorem box30336_15_gram8_checked : box30336_15_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram8_run box30336_15_gram8_left_eq box30336_15_gram8_right_eq box30336_15_gram9_checked box30336_15_gram16_checked

def box30336_15_gram6 : Tree 12 := .split 4 0xa19771b471a4a974 7 8 (72610256770087) box30336_15_gram7 box30336_15_gram8
private theorem box30336_15_gram6_checked : box30336_15_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram6_run box30336_15_gram6_left_eq box30336_15_gram6_right_eq box30336_15_gram7_checked box30336_15_gram8_checked

def box30336_15_gram5 : Tree 12 := .split 0 0x0 4 7 (-72610256770087) box30336_15_gram6 box30336_15_gram41
private theorem box30336_15_gram5_checked : box30336_15_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30336_15_gram5_run box30336_15_gram5_left_eq box30336_15_gram5_right_eq box30336_15_gram6_checked box30336_15_gram41_checked

def box30336_15_gram4 : Tree 12 := .split 0 0x0 7 8 (115344141586572) box30336_15_gram5 box30336_15_gram42
private theorem box30336_15_gram4_checked : box30336_15_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_15_gram4_run box30336_15_gram4_left_eq box30336_15_gram4_right_eq box30336_15_gram5_checked box30336_15_gram42_checked

def box30336_15_gram0 : Tree 12 := .split 6 0x74b9a1b491b482a37263a943 4 7 (-115344141586572) box30336_15_gram1 box30336_15_gram4
private theorem box30336_15_gram0_checked : box30336_15_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_15_start = true :=
  Tree.checkToFrom_split_eq box30336_15_gram0_run box30336_15_gram0_left_eq box30336_15_gram0_right_eq box30336_15_gram1_checked box30336_15_gram4_checked

def box30336_15 : CoherenceTree 12 := .box box30336_15_gram0

theorem box30336_15_checked : box30336_15.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30336_15_gram0)
    box30336_15_start_eq box30336_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
