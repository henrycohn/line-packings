module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.box22008_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.box22008_9_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box09.box22008_9_gram56

/-! # Gram checks for row 22008 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22008_9_gram1 : Tree 12 := .split 12 0x502121303210215321303210215321303210215321303210 3 11 (-131280148111517) box22008_9_gram2 box22008_9_gram31
private theorem box22008_9_gram1_checked : box22008_9_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_9_gram1_run box22008_9_gram1_left_eq box22008_9_gram1_right_eq box22008_9_gram2_checked box22008_9_gram31_checked

def box22008_9_gram0 : Tree 12 := .split 10 0x2153805150212130321021532130321073852153 1 11 (115052523533644) box22008_9_gram1 box22008_9_gram56
private theorem box22008_9_gram0_checked : box22008_9_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_9_start = true :=
  Tree.checkToFrom_split_eq box22008_9_gram0_run box22008_9_gram0_left_eq box22008_9_gram0_right_eq box22008_9_gram1_checked box22008_9_gram56_checked

def box22008_9 : CoherenceTree 12 := .box box22008_9_gram0

theorem box22008_9_checked : box22008_9.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22008_9_gram0)
    box22008_9_start_eq box22008_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
