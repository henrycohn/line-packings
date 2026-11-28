module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.box23068_9_gram66

/-! # Gram checks for row 23068 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_9_gram17 : Tree 12 := .split 4 0x712061b5703285b1 0 5 (185989286643108) box23068_9_gram18 box23068_9_gram29
private theorem box23068_9_gram17_checked : box23068_9_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram17_run box23068_9_gram17_left_eq box23068_9_gram17_right_eq box23068_9_gram18_checked box23068_9_gram29_checked

def box23068_9_gram3 : Tree 12 := .split 0 0x0 1 11 (52892710989012) box23068_9_gram4 box23068_9_gram17
private theorem box23068_9_gram3_checked : box23068_9_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram3_run box23068_9_gram3_left_eq box23068_9_gram3_right_eq box23068_9_gram4_checked box23068_9_gram17_checked

def box23068_9_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 0 5 (164496331078376) box23068_9_gram2 box23068_9_gram3
private theorem box23068_9_gram1_checked : box23068_9_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_9_gram1_run box23068_9_gram1_left_eq box23068_9_gram1_right_eq box23068_9_gram2_checked box23068_9_gram3_checked

def box23068_9_gram43 : Tree 12 := .split 3 0x7120703285b1 0 5 (185989286643108) box23068_9_gram44 box23068_9_gram55
private theorem box23068_9_gram43_checked : box23068_9_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box23068_9_gram43_run box23068_9_gram43_left_eq box23068_9_gram43_right_eq box23068_9_gram44_checked box23068_9_gram55_checked

def box23068_9_gram42 : Tree 12 := .split 7 0x2153213032102153213032102153 1 11 (110714753509728) box23068_9_gram43 box23068_9_gram66
private theorem box23068_9_gram42_checked : box23068_9_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram42_run box23068_9_gram42_left_eq box23068_9_gram42_right_eq box23068_9_gram43_checked box23068_9_gram66_checked

def box23068_9_gram40 : Tree 12 := .split 14 0x502121303210b1852153321021303210215321303210215321303210 0 5 (164496331078376) box23068_9_gram41 box23068_9_gram42
private theorem box23068_9_gram40_checked : box23068_9_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram40_run box23068_9_gram40_left_eq box23068_9_gram40_right_eq box23068_9_gram41_checked box23068_9_gram42_checked

def box23068_9_gram0 : Tree 12 := .split 3 0xa581b4814390 1 11 (82468015116110) box23068_9_gram1 box23068_9_gram40
private theorem box23068_9_gram0_checked : box23068_9_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_start = true :=
  Tree.checkToFrom_split_eq box23068_9_gram0_run box23068_9_gram0_left_eq box23068_9_gram0_right_eq box23068_9_gram1_checked box23068_9_gram40_checked

def box23068_9 : CoherenceTree 12 := .box box23068_9_gram0

theorem box23068_9_checked : box23068_9.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23068_9_gram0)
    box23068_9_start_eq box23068_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
