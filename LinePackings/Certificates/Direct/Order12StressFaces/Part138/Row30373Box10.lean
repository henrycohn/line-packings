module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.box30373_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.box30373_10_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.box30373_10_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box10.box30373_10_gram38

/-! # Gram checks for row 30373 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_10_gram28 : Tree 12 := .split 2 0x32707053 0 9 (166442494877996) box30373_10_gram29 box30373_10_gram38
private theorem box30373_10_gram28_checked : box30373_10_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram28_run box30373_10_gram28_left_eq box30373_10_gram28_right_eq box30373_10_gram29_checked box30373_10_gram38_checked

def box30373_10_gram10 : Tree 12 := .split 0 0x0 0 5 (103428245073392) box30373_10_gram11 box30373_10_gram28
private theorem box30373_10_gram10_checked : box30373_10_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_10_gram10_run box30373_10_gram10_left_eq box30373_10_gram10_right_eq box30373_10_gram11_checked box30373_10_gram28_checked

def box30373_10_gram0 : Tree 12 := .split 4 0x95739273a372a072 0 9 (125033311641218) box30373_10_gram1 box30373_10_gram10
private theorem box30373_10_gram0_checked : box30373_10_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_10_start = true :=
  Tree.checkToFrom_split_eq box30373_10_gram0_run box30373_10_gram0_left_eq box30373_10_gram0_right_eq box30373_10_gram1_checked box30373_10_gram10_checked

def box30373_10 : CoherenceTree 12 := .box box30373_10_gram0

theorem box30373_10_checked : box30373_10.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30373_10_gram0)
    box30373_10_start_eq box30373_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
