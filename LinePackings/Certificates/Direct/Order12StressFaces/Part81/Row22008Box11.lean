module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.box22008_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.box22008_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box11.box22008_11_gram62

/-! # Gram checks for row 22008 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box22008_11_gram1 : Tree 12 := .split 9 0x213032102153213032102153213032102153 3 11 (-132560542895747) box22008_11_gram2 box22008_11_gram29
private theorem box22008_11_gram1_checked : box22008_11_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_11_gram1_run box22008_11_gram1_left_eq box22008_11_gram1_right_eq box22008_11_gram2_checked box22008_11_gram29_checked

def box22008_11_gram0 : Tree 12 := .split 12 0x2130321021538051502121303210215321303210b3a92185 1 11 (113758655192431) box22008_11_gram1 box22008_11_gram62
private theorem box22008_11_gram0_checked : box22008_11_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_11_start = true :=
  Tree.checkToFrom_split_eq box22008_11_gram0_run box22008_11_gram0_left_eq box22008_11_gram0_right_eq box22008_11_gram1_checked box22008_11_gram62_checked

def box22008_11 : CoherenceTree 12 := .box box22008_11_gram0

theorem box22008_11_checked : box22008_11.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22008_11_gram0)
    box22008_11_start_eq box22008_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
