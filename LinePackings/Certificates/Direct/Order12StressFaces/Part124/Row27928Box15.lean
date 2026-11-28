module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.box27928_15_gram68

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27928_15_gram11 : Tree 12 := .split 0 0x0 1 9 (54291973311744) box27928_15_gram12 box27928_15_gram21
private theorem box27928_15_gram11_checked : box27928_15_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram11_run box27928_15_gram11_left_eq box27928_15_gram11_right_eq box27928_15_gram12_checked box27928_15_gram21_checked

def box27928_15_gram3 : Tree 12 := .split 3 0x862182912190 1 6 (64427994990241) box27928_15_gram4 box27928_15_gram11
private theorem box27928_15_gram3_checked : box27928_15_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram3_run box27928_15_gram3_left_eq box27928_15_gram3_right_eq box27928_15_gram4_checked box27928_15_gram11_checked

def box27928_15_gram32 : Tree 12 := .split 2 0x81939031 1 6 (64427994990241) box27928_15_gram33 box27928_15_gram48
private theorem box27928_15_gram32_checked : box27928_15_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram32_run box27928_15_gram32_left_eq box27928_15_gram32_right_eq box27928_15_gram33_checked box27928_15_gram48_checked

def box27928_15_gram2 : Tree 12 := .split 0 0x0 1 9 (74830063046596) box27928_15_gram3 box27928_15_gram32
private theorem box27928_15_gram2_checked : box27928_15_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram2_run box27928_15_gram2_left_eq box27928_15_gram2_right_eq box27928_15_gram3_checked box27928_15_gram32_checked

def box27928_15_gram1 : Tree 12 := .split 2 0x82308091 1 6 (98979618026880) box27928_15_gram2 box27928_15_gram55
private theorem box27928_15_gram1_checked : box27928_15_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram1_run box27928_15_gram1_left_eq box27928_15_gram1_right_eq box27928_15_gram2_checked box27928_15_gram55_checked

def box27928_15_gram0 : Tree 12 := .split 4 0x5263b65321303210 1 9 (115906242516301) box27928_15_gram1 box27928_15_gram68
private theorem box27928_15_gram0_checked : box27928_15_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_start = true :=
  Tree.checkToFrom_split_eq box27928_15_gram0_run box27928_15_gram0_left_eq box27928_15_gram0_right_eq box27928_15_gram1_checked box27928_15_gram68_checked

def box27928_15 : CoherenceTree 12 := .box box27928_15_gram0

theorem box27928_15_checked : box27928_15.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27928_15_gram0)
    box27928_15_start_eq box27928_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
