module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.box27923_15_gram34

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27923_15_gram15 : Tree 12 := .split 10 0x8541954181939173913094b8b475907354717031 3 7 (87539667434026) box27923_15_gram16 box27923_15_gram21
private theorem box27923_15_gram15_checked : box27923_15_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27923_15_gram15_run box27923_15_gram15_left_eq box27923_15_gram15_right_eq box27923_15_gram16_checked box27923_15_gram21_checked

def box27923_15_gram11 : Tree 12 := .split 3 0xb7839783b973 1 7 (-91719255943178) box27923_15_gram12 box27923_15_gram15
private theorem box27923_15_gram11_checked : box27923_15_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram11_run box27923_15_gram11_left_eq box27923_15_gram11_right_eq box27923_15_gram12_checked box27923_15_gram15_checked

def box27923_15_gram10 : Tree 12 := .split 6 0x502121309283827382713271 3 7 (98296824205453) box27923_15_gram11 box27923_15_gram26
private theorem box27923_15_gram10_checked : box27923_15_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram10_run box27923_15_gram10_left_eq box27923_15_gram10_right_eq box27923_15_gram11_checked box27923_15_gram26_checked

def box27923_15_gram9 : Tree 12 := .split 0 0x0 1 7 (-71104961279986) box27923_15_gram10 box27923_15_gram33
private theorem box27923_15_gram9_checked : box27923_15_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_15_gram9_run box27923_15_gram9_left_eq box27923_15_gram9_right_eq box27923_15_gram10_checked box27923_15_gram33_checked

def box27923_15_gram3 : Tree 12 := .split 0 0x0 3 7 (76782510662599) box27923_15_gram4 box27923_15_gram9
private theorem box27923_15_gram3_checked : box27923_15_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_15_gram3_run box27923_15_gram3_left_eq box27923_15_gram3_right_eq box27923_15_gram4_checked box27923_15_gram9_checked

def box27923_15_gram1 : Tree 12 := .split 0 0x0 1 7 (-112333550606370) box27923_15_gram2 box27923_15_gram3
private theorem box27923_15_gram1_checked : box27923_15_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram1_run box27923_15_gram1_left_eq box27923_15_gram1_right_eq box27923_15_gram2_checked box27923_15_gram3_checked

def box27923_15_gram0 : Tree 12 := .split 3 0x3210b1522150 3 7 (119811137748307) box27923_15_gram1 box27923_15_gram34
private theorem box27923_15_gram0_checked : box27923_15_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_start = true :=
  Tree.checkToFrom_split_eq box27923_15_gram0_run box27923_15_gram0_left_eq box27923_15_gram0_right_eq box27923_15_gram1_checked box27923_15_gram34_checked

def box27923_15 : CoherenceTree 12 := .box box27923_15_gram0

theorem box27923_15_checked : box27923_15.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27923_15_gram0)
    box27923_15_start_eq box27923_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
