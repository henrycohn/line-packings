module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.box12134_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.box12134_11_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.box12134_11_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.box12134_11_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.box12134_11_gram200

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_11_gram1 : Tree 12 := .split 0 0x0 3 10 (-116858542213403) box12134_11_gram2 box12134_11_gram35
private theorem box12134_11_gram1_checked : box12134_11_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram1_run box12134_11_gram1_left_eq box12134_11_gram1_right_eq box12134_11_gram2_checked box12134_11_gram35_checked

def box12134_11_gram134 : Tree 12 := .split 0 0x0 9 10 (116858542213402) box12134_11_gram135 box12134_11_gram200
private theorem box12134_11_gram134_checked : box12134_11_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram106_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram134_run box12134_11_gram134_left_eq box12134_11_gram134_right_eq box12134_11_gram135_checked box12134_11_gram200_checked

def box12134_11_gram106 : Tree 12 := .split 1 0x5398 3 10 (-116858542213403) box12134_11_gram107 box12134_11_gram134
private theorem box12134_11_gram106_checked : box12134_11_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram106_run box12134_11_gram106_left_eq box12134_11_gram106_right_eq box12134_11_gram107_checked box12134_11_gram134_checked

def box12134_11_gram0 : Tree 12 := .split 13 0x213065b2321095b821303210a8b592b5b495b765437121303210 3 9 (116858542213402) box12134_11_gram1 box12134_11_gram106
private theorem box12134_11_gram0_checked : box12134_11_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_start = true :=
  Tree.checkToFrom_split_eq box12134_11_gram0_run box12134_11_gram0_left_eq box12134_11_gram0_right_eq box12134_11_gram1_checked box12134_11_gram106_checked

def box12134_11 : CoherenceTree 12 := .box box12134_11_gram0

theorem box12134_11_checked : box12134_11.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12134_11_gram0)
    box12134_11_start_eq box12134_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
