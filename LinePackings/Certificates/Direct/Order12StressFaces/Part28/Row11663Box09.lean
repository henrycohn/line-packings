module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box09.box11663_9_gram116

/-! # Gram checks for row 11663 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11663_9_gram75 : Tree 12 := .split 1 0x90b6 3 11 (92379220116636) box11663_9_gram76 box11663_9_gram83
private theorem box11663_9_gram75_checked : box11663_9_gram75.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram75_run box11663_9_gram75_left_eq box11663_9_gram75_right_eq box11663_9_gram76_checked box11663_9_gram83_checked

def box11663_9_gram65 : Tree 12 := .split 1 0x96b8 0 11 (99162175445331) box11663_9_gram66 box11663_9_gram75
private theorem box11663_9_gram65_checked : box11663_9_gram65.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram65_run box11663_9_gram65_left_eq box11663_9_gram65_right_eq box11663_9_gram66_checked box11663_9_gram75_checked

def box11663_9_gram64 : Tree 12 := .split 0 0x0 8 11 (-69094882116934) box11663_9_gram65 box11663_9_gram92
private theorem box11663_9_gram64_checked : box11663_9_gram64.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram64_run box11663_9_gram64_left_eq box11663_9_gram64_right_eq box11663_9_gram65_checked box11663_9_gram92_checked

def box11663_9_gram48 : Tree 12 := .split 0 0x0 3 11 (69358615698395) box11663_9_gram49 box11663_9_gram64
private theorem box11663_9_gram48_checked : box11663_9_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram47_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram48_run box11663_9_gram48_left_eq box11663_9_gram48_right_eq box11663_9_gram49_checked box11663_9_gram64_checked

def box11663_9_gram47 : Tree 12 := .split 0 0x0 0 11 (135268864366168) box11663_9_gram48 box11663_9_gram93
private theorem box11663_9_gram47_checked : box11663_9_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram47_run box11663_9_gram47_left_eq box11663_9_gram47_right_eq box11663_9_gram48_checked box11663_9_gram93_checked

def box11663_9_gram29 : Tree 12 := .split 0 0x0 8 11 (-114872357371954) box11663_9_gram30 box11663_9_gram47
private theorem box11663_9_gram29_checked : box11663_9_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box11663_9_gram29_run box11663_9_gram29_left_eq box11663_9_gram29_right_eq box11663_9_gram30_checked box11663_9_gram47_checked

def box11663_9_gram28 : Tree 12 := .split 0 0x0 3 11 (115399824534877) box11663_9_gram29 box11663_9_gram116
private theorem box11663_9_gram28_checked : box11663_9_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11663_9_gram28_run box11663_9_gram28_left_eq box11663_9_gram28_right_eq box11663_9_gram29_checked box11663_9_gram116_checked

def box11663_9_gram0 : Tree 12 := .split 11 0x3260b4a984a9a49595a47263b0637063603290414031 0 11 (63055486524495) box11663_9_gram1 box11663_9_gram28
private theorem box11663_9_gram0_checked : box11663_9_gram0.checkToFrom row11663Orientation.signs (fun _ => false) box11663_9_start = true :=
  Tree.checkToFrom_split_eq box11663_9_gram0_run box11663_9_gram0_left_eq box11663_9_gram0_right_eq box11663_9_gram1_checked box11663_9_gram28_checked

def box11663_9 : CoherenceTree 12 := .box box11663_9_gram0

theorem box11663_9_checked : box11663_9.withAngles row11663Pattern row11663Orientation.signs row11663Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11663Pattern) (s := row11663Orientation.signs) (cuts := row11663Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11663_9_gram0)
    box11663_9_start_eq box11663_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
