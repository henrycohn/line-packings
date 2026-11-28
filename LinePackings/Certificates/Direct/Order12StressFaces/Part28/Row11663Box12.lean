module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram109
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.box11663_12_gram144

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_12_gram83 : Tree 12 := .split 3 0x90b6603232b0 3 11 (94839057151026) box11663_12_gram84 box11663_12_gram97
private theorem box11663_12_gram83_checked : box11663_12_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram83_run box11663_12_gram83_left_eq box11663_12_gram83_right_eq box11663_12_gram84_checked box11663_12_gram97_checked

def box11663_12_gram71 : Tree 12 := .split 1 0x96b8 0 11 (103899361910063) box11663_12_gram72 box11663_12_gram83
private theorem box11663_12_gram71_checked : box11663_12_gram71.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram71_run box11663_12_gram71_left_eq box11663_12_gram71_right_eq box11663_12_gram72_checked box11663_12_gram83_checked

def box11663_12_gram70 : Tree 12 := .split 0 0x0 8 11 (-70861200318567) box11663_12_gram71 box11663_12_gram108
private theorem box11663_12_gram70_checked : box11663_12_gram70.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram70_run box11663_12_gram70_left_eq box11663_12_gram70_right_eq box11663_12_gram71_checked box11663_12_gram108_checked

def box11663_12_gram54 : Tree 12 := .split 0 0x0 3 11 (72088758595503) box11663_12_gram55 box11663_12_gram70
private theorem box11663_12_gram54_checked : box11663_12_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram54_run box11663_12_gram54_left_eq box11663_12_gram54_right_eq box11663_12_gram55_checked box11663_12_gram70_checked

def box11663_12_gram53 : Tree 12 := .split 0 0x0 0 11 (138796424582922) box11663_12_gram54 box11663_12_gram109
private theorem box11663_12_gram53_checked : box11663_12_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram53_run box11663_12_gram53_left_eq box11663_12_gram53_right_eq box11663_12_gram54_checked box11663_12_gram109_checked

def box11663_12_gram29 : Tree 12 := .split 0 0x0 8 11 (-115134239152676) box11663_12_gram30 box11663_12_gram53
private theorem box11663_12_gram29_checked : box11663_12_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram29_run box11663_12_gram29_left_eq box11663_12_gram29_right_eq box11663_12_gram30_checked box11663_12_gram53_checked

def box11663_12_gram28 : Tree 12 := .split 0 0x0 3 11 (117589355706549) box11663_12_gram29 box11663_12_gram144
private theorem box11663_12_gram28_checked : box11663_12_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram28_run box11663_12_gram28_left_eq box11663_12_gram28_right_eq box11663_12_gram29_checked box11663_12_gram144_checked

def box11663_12_gram0 : Tree 12 := .split 10 0xa49595a4b4a984a974a9a495b063603240313260 0 11 (69002299237205) box11663_12_gram1 box11663_12_gram28
private theorem box11663_12_gram0_checked : box11663_12_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_start = true :=
  Tree.checkToFrom_split_eq box11663_12_gram0_run box11663_12_gram0_left_eq box11663_12_gram0_right_eq box11663_12_gram1_checked box11663_12_gram28_checked

def box11663_12 : CoherenceTree 12 := .box box11663_12_gram0

theorem box11663_12_checked : box11663_12.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11663_12_gram0)
    box11663_12_start_eq box11663_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
