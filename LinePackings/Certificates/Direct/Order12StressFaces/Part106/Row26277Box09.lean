module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.box26277_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.box26277_9_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.box26277_9_gram24

/-! # Gram checks for row 26277 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26277_9_gram6 : Tree 12 := .split 0 0x0 0 11 (140831461994385) box26277_9_gram7 box26277_9_gram24
private theorem box26277_9_gram6_checked : box26277_9_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram6_run box26277_9_gram6_left_eq box26277_9_gram6_right_eq box26277_9_gram7_checked box26277_9_gram24_checked

def box26277_9_gram0 : Tree 12 := .split 7 0xb074715370328531502154702150 0 11 (74180681780929) box26277_9_gram1 box26277_9_gram6
private theorem box26277_9_gram0_checked : box26277_9_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_start = true :=
  Tree.checkToFrom_split_eq box26277_9_gram0_run box26277_9_gram0_left_eq box26277_9_gram0_right_eq box26277_9_gram1_checked box26277_9_gram6_checked

def box26277_9 : CoherenceTree 12 := .box box26277_9_gram0

theorem box26277_9_checked : box26277_9.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26277_9_gram0)
    box26277_9_start_eq box26277_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
