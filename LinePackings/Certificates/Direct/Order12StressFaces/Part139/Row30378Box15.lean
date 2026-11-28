module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.box30378_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.box30378_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.box30378_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.box30378_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box15.box30378_15_gram20

/-! # Gram checks for row 30378 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30378_15_gram11 : Tree 12 := .split 39 0x9086b0768093a0636082b4979086b093809374baa597b49790866082605274baa5b8659896b798a763a7ba97a697b497a09350939783a07374a9b3a995b875b853b898b798a7b3a7a38790879783 7 11 (43107991887539) box30378_15_gram12 box30378_15_gram19
private theorem box30378_15_gram11_checked : box30378_15_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30378_15_gram11_run box30378_15_gram11_left_eq box30378_15_gram11_right_eq box30378_15_gram12_checked box30378_15_gram19_checked

def box30378_15_gram3 : Tree 12 := .split 2 0x98a77083 7 8 (136718833725093) box30378_15_gram4 box30378_15_gram11
private theorem box30378_15_gram3_checked : box30378_15_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30378_15_gram3_run box30378_15_gram3_left_eq box30378_15_gram3_right_eq box30378_15_gram4_checked box30378_15_gram11_checked

def box30378_15_gram2 : Tree 12 := .split 4 0x96ba98b798a7a697 7 8 (151017606763340) box30378_15_gram3 box30378_15_gram20
private theorem box30378_15_gram2_checked : box30378_15_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_15_gram2_run box30378_15_gram2_left_eq box30378_15_gram2_right_eq box30378_15_gram3_checked box30378_15_gram20_checked

def box30378_15_gram0 : Tree 12 := .split 33 0xa3b987a998b7b3a7a3b987a998b7b3a7a3b987a998b796b7b3a7a9b7a6b797ba87ba96baa3b9b7a987a9b4a9a9b7b3a7ba97a39797ba75b9b7a9a9b7ba97a697b796 7 8 (122420060686847) box30378_15_gram1 box30378_15_gram2
private theorem box30378_15_gram0_checked : box30378_15_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_15_start = true :=
  Tree.checkToFrom_split_eq box30378_15_gram0_run box30378_15_gram0_left_eq box30378_15_gram0_right_eq box30378_15_gram1_checked box30378_15_gram2_checked

def box30378_15 : CoherenceTree 12 := .box box30378_15_gram0

theorem box30378_15_checked : box30378_15.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30378_15_gram0)
    box30378_15_start_eq box30378_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
