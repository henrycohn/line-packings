module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.box27141_15_gram112

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27141_15_gram1 : Tree 12 := .split 1 0xa165 4 6 (-82336894351803) box27141_15_gram2 box27141_15_gram17
private theorem box27141_15_gram1_checked : box27141_15_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram1_run box27141_15_gram1_left_eq box27141_15_gram1_right_eq box27141_15_gram2_checked box27141_15_gram17_checked

def box27141_15_gram53 : Tree 12 := .split 3 0x849393a4a964 1 6 (132722931492699) box27141_15_gram54 box27141_15_gram63
private theorem box27141_15_gram53_checked : box27141_15_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram53_run box27141_15_gram53_left_eq box27141_15_gram53_right_eq box27141_15_gram54_checked box27141_15_gram63_checked

def box27141_15_gram41 : Tree 12 := .split 0 0x0 4 6 (-69221763752253) box27141_15_gram42 box27141_15_gram53
private theorem box27141_15_gram41_checked : box27141_15_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram41_run box27141_15_gram41_left_eq box27141_15_gram41_right_eq box27141_15_gram42_checked box27141_15_gram53_checked

def box27141_15_gram40 : Tree 12 := .split 6 0x74a642a693a463a4a9646041 1 6 (143719492372233) box27141_15_gram41 box27141_15_gram70
private theorem box27141_15_gram40_checked : box27141_15_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram40_run box27141_15_gram40_left_eq box27141_15_gram40_right_eq box27141_15_gram41_checked box27141_15_gram70_checked

def box27141_15_gram85 : Tree 12 := .split 4 0x76a2b165b6916041 4 6 (-42991502553153) box27141_15_gram86 box27141_15_gram95
private theorem box27141_15_gram85_checked : box27141_15_gram85.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram85_run box27141_15_gram85_left_eq box27141_15_gram85_right_eq box27141_15_gram86_checked box27141_15_gram95_checked

def box27141_15_gram71 : Tree 12 := .split 2 0xa041a164 1 6 (143719492372233) box27141_15_gram72 box27141_15_gram85
private theorem box27141_15_gram71_checked : box27141_15_gram71.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram71_run box27141_15_gram71_left_eq box27141_15_gram71_right_eq box27141_15_gram72_checked box27141_15_gram85_checked

def box27141_15_gram39 : Tree 12 := .split 3 0x86b998b1b165 4 6 (-56106633152703) box27141_15_gram40 box27141_15_gram71
private theorem box27141_15_gram39_checked : box27141_15_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram39_run box27141_15_gram39_left_eq box27141_15_gram39_right_eq box27141_15_gram40_checked box27141_15_gram71_checked

def box27141_15_gram38 : Tree 12 := .split 0 0x0 1 6 (165712614131302) box27141_15_gram39 box27141_15_gram112
private theorem box27141_15_gram38_checked : box27141_15_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram38_run box27141_15_gram38_left_eq box27141_15_gram38_right_eq box27141_15_gram39_checked box27141_15_gram112_checked

def box27141_15_gram36 : Tree 12 := .split 1 0xb691 4 6 (-82336894351803) box27141_15_gram37 box27141_15_gram38
private theorem box27141_15_gram36_checked : box27141_15_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram36_run box27141_15_gram36_left_eq box27141_15_gram36_right_eq box27141_15_gram37_checked box27141_15_gram38_checked

def box27141_15_gram0 : Tree 12 := .split 9 0x321074a692a663a454a3a04398b1b0419041 1 6 (121726370613165) box27141_15_gram1 box27141_15_gram36
private theorem box27141_15_gram0_checked : box27141_15_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_start = true :=
  Tree.checkToFrom_split_eq box27141_15_gram0_run box27141_15_gram0_left_eq box27141_15_gram0_right_eq box27141_15_gram1_checked box27141_15_gram36_checked

def box27141_15 : CoherenceTree 12 := .box box27141_15_gram0

theorem box27141_15_checked : box27141_15.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27141_15_gram0)
    box27141_15_start_eq box27141_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
