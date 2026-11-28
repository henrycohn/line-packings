module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box11.box11663_11_gram136

/-! # Gram checks for row 11663 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_11_gram83 : Tree 12 := .split 2 0x90b66032 3 11 (94017899261326) box11663_11_gram84 box11663_11_gram95
private theorem box11663_11_gram83_checked : box11663_11_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram83_run box11663_11_gram83_left_eq box11663_11_gram83_right_eq box11663_11_gram84_checked box11663_11_gram95_checked

def box11663_11_gram71 : Tree 12 := .split 1 0x96b8 0 11 (102297059168270) box11663_11_gram72 box11663_11_gram83
private theorem box11663_11_gram71_checked : box11663_11_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram71_run box11663_11_gram71_left_eq box11663_11_gram71_right_eq box11663_11_gram72_checked box11663_11_gram83_checked

def box11663_11_gram70 : Tree 12 := .split 0 0x0 8 11 (-70274246969372) box11663_11_gram71 box11663_11_gram106
private theorem box11663_11_gram70_checked : box11663_11_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram70_run box11663_11_gram70_left_eq box11663_11_gram70_right_eq box11663_11_gram71_checked box11663_11_gram106_checked

def box11663_11_gram54 : Tree 12 := .split 0 0x0 3 11 (71177256309250) box11663_11_gram55 box11663_11_gram70
private theorem box11663_11_gram54_checked : box11663_11_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram54_run box11663_11_gram54_left_eq box11663_11_gram54_right_eq box11663_11_gram55_checked box11663_11_gram70_checked

def box11663_11_gram53 : Tree 12 := .split 0 0x0 0 11 (137605077452749) box11663_11_gram54 box11663_11_gram107
private theorem box11663_11_gram53_checked : box11663_11_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram53_run box11663_11_gram53_left_eq box11663_11_gram53_right_eq box11663_11_gram54_checked box11663_11_gram107_checked

def box11663_11_gram29 : Tree 12 := .split 0 0x0 8 11 (-115052523533645) box11663_11_gram30 box11663_11_gram53
private theorem box11663_11_gram29_checked : box11663_11_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_11_gram29_run box11663_11_gram29_left_eq box11663_11_gram29_right_eq box11663_11_gram30_checked box11663_11_gram53_checked

def box11663_11_gram28 : Tree 12 := .split 0 0x0 3 11 (116858542213402) box11663_11_gram29 box11663_11_gram136
private theorem box11663_11_gram28_checked : box11663_11_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_11_gram28_run box11663_11_gram28_left_eq box11663_11_gram28_right_eq box11663_11_gram29_checked box11663_11_gram136_checked

def box11663_11_gram0 : Tree 12 := .split 9 0x95a43260b5a9b4a9a495b063603290414031 0 11 (66989040883791) box11663_11_gram1 box11663_11_gram28
private theorem box11663_11_gram0_checked : box11663_11_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_11_start = true :=
  Tree.checkToFrom_split_eq box11663_11_gram0_run box11663_11_gram0_left_eq box11663_11_gram0_right_eq box11663_11_gram1_checked box11663_11_gram28_checked

def box11663_11 : CoherenceTree 12 := .box box11663_11_gram0

theorem box11663_11_checked : box11663_11.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11663_11_gram0)
    box11663_11_start_eq box11663_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
