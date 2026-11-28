module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box09.box12134_9_gram212

/-! # Gram checks for row 12134 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12134_9_gram37 : Tree 12 := .split 0 0x0 9 10 (115399824534877) box12134_9_gram38 box12134_9_gram77
private theorem box12134_9_gram37_checked : box12134_9_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram37_run box12134_9_gram37_left_eq box12134_9_gram37_right_eq box12134_9_gram38_checked box12134_9_gram77_checked

def box12134_9_gram1 : Tree 12 := .split 0 0x0 3 10 (-115399824534878) box12134_9_gram2 box12134_9_gram37
private theorem box12134_9_gram1_checked : box12134_9_gram1.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12134_9_gram1_run box12134_9_gram1_left_eq box12134_9_gram1_right_eq box12134_9_gram2_checked box12134_9_gram37_checked

def box12134_9_gram142 : Tree 12 := .split 0 0x0 9 10 (115399824534877) box12134_9_gram143 box12134_9_gram212
private theorem box12134_9_gram142_checked : box12134_9_gram142.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram110_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram142_run box12134_9_gram142_left_eq box12134_9_gram142_right_eq box12134_9_gram143_checked box12134_9_gram212_checked

def box12134_9_gram110 : Tree 12 := .split 1 0x5398 3 10 (-115399824534878) box12134_9_gram111 box12134_9_gram142
private theorem box12134_9_gram110_checked : box12134_9_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12134_9_gram110_run box12134_9_gram110_left_eq box12134_9_gram110_right_eq box12134_9_gram111_checked box12134_9_gram142_checked

def box12134_9_gram0 : Tree 12 := .split 12 0x3210213032102130321095b865b2a8b596b586b59285b765 3 9 (115399824534877) box12134_9_gram1 box12134_9_gram110
private theorem box12134_9_gram0_checked : box12134_9_gram0.checkToFrom row12134Orientation.signs (fun _ => false) box12134_9_start = true :=
  Tree.checkToFrom_split_eq box12134_9_gram0_run box12134_9_gram0_left_eq box12134_9_gram0_right_eq box12134_9_gram1_checked box12134_9_gram110_checked

def box12134_9 : CoherenceTree 12 := .box box12134_9_gram0

theorem box12134_9_checked : box12134_9.withAngles row12134Pattern row12134Orientation.signs row12134Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12134Pattern) (s := row12134Orientation.signs) (cuts := row12134Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12134_9_gram0)
    box12134_9_start_eq box12134_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
