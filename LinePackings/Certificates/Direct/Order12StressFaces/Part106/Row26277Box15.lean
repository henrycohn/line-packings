module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.box26277_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.box26277_15_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.box26277_15_gram30

/-! # Gram checks for row 26277 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_15_gram6 : Tree 12 := .split 0 0x0 0 11 (147076770157187) box26277_15_gram7 box26277_15_gram30
private theorem box26277_15_gram6_checked : box26277_15_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram6_run box26277_15_gram6_left_eq box26277_15_gram6_right_eq box26277_15_gram7_checked box26277_15_gram30_checked

def box26277_15_gram0 : Tree 12 := .split 8 0x502121507140b0747153705385315470 0 11 (84454682664936) box26277_15_gram1 box26277_15_gram6
private theorem box26277_15_gram0_checked : box26277_15_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_start = true :=
  Tree.checkToFrom_split_eq box26277_15_gram0_run box26277_15_gram0_left_eq box26277_15_gram0_right_eq box26277_15_gram1_checked box26277_15_gram6_checked

def box26277_15 : CoherenceTree 12 := .box box26277_15_gram0

theorem box26277_15_checked : box26277_15.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26277_15_gram0)
    box26277_15_start_eq box26277_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
