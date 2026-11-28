module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.box5498_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.box5498_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.box5498_10_gram80

/-! # Gram checks for row 5498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5498_10_gram1 : Tree 12 := .split 15 0x603221303210726332612130321032612130321032612130321032612130 3 8 (114965182942012) box5498_10_gram2 box5498_10_gram55
private theorem box5498_10_gram1_checked : box5498_10_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram1_run box5498_10_gram1_left_eq box5498_10_gram1_right_eq box5498_10_gram2_checked box5498_10_gram55_checked

def box5498_10_gram0 : Tree 12 := .split 11 0x71633261213076b3b163326183b7b376b49575a476b3 2 8 (-116128698489512) box5498_10_gram1 box5498_10_gram80
private theorem box5498_10_gram0_checked : box5498_10_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_start = true :=
  Tree.checkToFrom_split_eq box5498_10_gram0_run box5498_10_gram0_left_eq box5498_10_gram0_right_eq box5498_10_gram1_checked box5498_10_gram80_checked

def box5498_10 : CoherenceTree 12 := .box box5498_10_gram0

theorem box5498_10_checked : box5498_10.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5498_10_gram0)
    box5498_10_start_eq box5498_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
