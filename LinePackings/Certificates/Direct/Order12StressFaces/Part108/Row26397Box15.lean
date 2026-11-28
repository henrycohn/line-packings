module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram62
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram64
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.box26397_15_gram134

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_15_gram28 : Tree 12 := .split 0 0x0 4 7 (-97309804089542) box26397_15_gram29 box26397_15_gram40
private theorem box26397_15_gram28_checked : box26397_15_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram28_run box26397_15_gram28_left_eq box26397_15_gram28_right_eq box26397_15_gram29_checked box26397_15_gram40_checked

def box26397_15_gram26 : Tree 12 := .split 1 0xa784 2 4 (-135111597104455) box26397_15_gram27 box26397_15_gram28
private theorem box26397_15_gram26_checked : box26397_15_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram26_run box26397_15_gram26_left_eq box26397_15_gram26_right_eq box26397_15_gram27_checked box26397_15_gram28_checked

def box26397_15_gram63 : Tree 12 := .split 0 0x0 4 7 (-52354182665582) box26397_15_gram64 box26397_15_gram91
private theorem box26397_15_gram63_checked : box26397_15_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram63_run box26397_15_gram63_left_eq box26397_15_gram63_right_eq box26397_15_gram64_checked box26397_15_gram91_checked

def box26397_15_gram61 : Tree 12 := .split 0 0x0 2 4 (-135111597104455) box26397_15_gram62 box26397_15_gram63
private theorem box26397_15_gram61_checked : box26397_15_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram61_run box26397_15_gram61_left_eq box26397_15_gram61_right_eq box26397_15_gram62_checked box26397_15_gram63_checked

def box26397_15_gram25 : Tree 12 := .split 2 0x32402140 4 7 (-74831993377562) box26397_15_gram26 box26397_15_gram61
private theorem box26397_15_gram25_checked : box26397_15_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram25_run box26397_15_gram25_left_eq box26397_15_gram25_right_eq box26397_15_gram26_checked box26397_15_gram61_checked

def box26397_15_gram114 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box26397_15_gram115 box26397_15_gram134
private theorem box26397_15_gram114_checked : box26397_15_gram114.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram114_run box26397_15_gram114_left_eq box26397_15_gram114_right_eq box26397_15_gram115_checked box26397_15_gram134_checked

def box26397_15_gram24 : Tree 12 := .split 0 0x0 2 4 (-104913141760135) box26397_15_gram25 box26397_15_gram114
private theorem box26397_15_gram24_checked : box26397_15_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram24_run box26397_15_gram24_left_eq box26397_15_gram24_right_eq box26397_15_gram25_checked box26397_15_gram114_checked

def box26397_15_gram0 : Tree 12 := .split 12 0xb165216075a971b895a3a793a043904386b1b2615261b061 4 7 (-119787614801521) box26397_15_gram1 box26397_15_gram24
private theorem box26397_15_gram0_checked : box26397_15_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_start = true :=
  Tree.checkToFrom_split_eq box26397_15_gram0_run box26397_15_gram0_left_eq box26397_15_gram0_right_eq box26397_15_gram1_checked box26397_15_gram24_checked

def box26397_15 : CoherenceTree 12 := .box box26397_15_gram0

theorem box26397_15_checked : box26397_15.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26397_15_gram0)
    box26397_15_start_eq box26397_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
