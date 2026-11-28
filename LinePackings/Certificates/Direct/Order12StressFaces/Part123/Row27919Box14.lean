module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram94
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram140
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram166
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.box27919_14_gram174

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_14_gram38 : Tree 12 := .split 5 0x85b28273327081737031 1 7 (-82548382691981) box27919_14_gram39 box27919_14_gram46
private theorem box27919_14_gram38_checked : box27919_14_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram38_run box27919_14_gram38_left_eq box27919_14_gram38_right_eq box27919_14_gram39_checked box27919_14_gram46_checked

def box27919_14_gram28 : Tree 12 := .split 2 0x43755471 3 7 (39879991436146) box27919_14_gram29 box27919_14_gram38
private theorem box27919_14_gram28_checked : box27919_14_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram28_run box27919_14_gram28_left_eq box27919_14_gram28_right_eq box27919_14_gram29_checked box27919_14_gram38_checked

def box27919_14_gram12 : Tree 12 := .split 1 0x9783 1 7 (-93302386778635) box27919_14_gram13 box27919_14_gram28
private theorem box27919_14_gram12_checked : box27919_14_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram12_run box27919_14_gram12_left_eq box27919_14_gram12_right_eq box27919_14_gram13_checked box27919_14_gram28_checked

def box27919_14_gram70 : Tree 12 := .split 7 0x3210978321303210213032103271 1 7 (-104056390865289) box27919_14_gram71 box27919_14_gram76
private theorem box27919_14_gram70_checked : box27919_14_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram70_run box27919_14_gram70_left_eq box27919_14_gram70_right_eq box27919_14_gram71_checked box27919_14_gram76_checked

def box27919_14_gram54 : Tree 12 := .split 9 0x4350502121303210b17585b2b78182713271 3 7 (62083249791020) box27919_14_gram55 box27919_14_gram70
private theorem box27919_14_gram54_checked : box27919_14_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram54_run box27919_14_gram54_left_eq box27919_14_gram54_right_eq box27919_14_gram55_checked box27919_14_gram70_checked

def box27919_14_gram86 : Tree 12 := .split 3 0x978385418173 1 7 (-82548382691981) box27919_14_gram87 box27919_14_gram94
private theorem box27919_14_gram86_checked : box27919_14_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram86_run box27919_14_gram86_left_eq box27919_14_gram86_right_eq box27919_14_gram87_checked box27919_14_gram94_checked

def box27919_14_gram105 : Tree 12 := .split 3 0x854197838173 1 7 (-82548382691981) box27919_14_gram106 box27919_14_gram113
private theorem box27919_14_gram105_checked : box27919_14_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram105_run box27919_14_gram105_left_eq box27919_14_gram105_right_eq box27919_14_gram106_checked box27919_14_gram113_checked

def box27919_14_gram85 : Tree 12 := .split 2 0x43755471 3 7 (62083249791020) box27919_14_gram86 box27919_14_gram105
private theorem box27919_14_gram85_checked : box27919_14_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram85_run box27919_14_gram85_left_eq box27919_14_gram85_right_eq box27919_14_gram86_checked box27919_14_gram105_checked

def box27919_14_gram53 : Tree 12 := .split 0 0x0 1 7 (-93302386778635) box27919_14_gram54 box27919_14_gram85
private theorem box27919_14_gram53_checked : box27919_14_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram53_run box27919_14_gram53_left_eq box27919_14_gram53_right_eq box27919_14_gram54_checked box27919_14_gram85_checked

def box27919_14_gram11 : Tree 12 := .split 0 0x0 3 7 (50981620613583) box27919_14_gram12 box27919_14_gram53
private theorem box27919_14_gram11_checked : box27919_14_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram11_run box27919_14_gram11_left_eq box27919_14_gram11_right_eq box27919_14_gram12_checked box27919_14_gram53_checked

def box27919_14_gram10 : Tree 12 := .split 0 0x0 1 7 (-71794378605327) box27919_14_gram11 box27919_14_gram124
private theorem box27919_14_gram10_checked : box27919_14_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram10_run box27919_14_gram10_left_eq box27919_14_gram10_right_eq box27919_14_gram11_checked box27919_14_gram124_checked

def box27919_14_gram139 : Tree 12 := .split 1 0x5471 3 7 (84286508145894) box27919_14_gram140 box27919_14_gram155
private theorem box27919_14_gram139_checked : box27919_14_gram139.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram139_run box27919_14_gram139_left_eq box27919_14_gram139_right_eq box27919_14_gram140_checked box27919_14_gram155_checked

def box27919_14_gram127 : Tree 12 := .split 0 0x0 1 7 (-93302386778635) box27919_14_gram128 box27919_14_gram139
private theorem box27919_14_gram127_checked : box27919_14_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram127_run box27919_14_gram127_left_eq box27919_14_gram127_right_eq box27919_14_gram128_checked box27919_14_gram139_checked

def box27919_14_gram126 : Tree 12 := .split 3 0x85b282713271 3 7 (95388137323331) box27919_14_gram127 box27919_14_gram166
private theorem box27919_14_gram126_checked : box27919_14_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram126_run box27919_14_gram126_left_eq box27919_14_gram126_right_eq box27919_14_gram127_checked box27919_14_gram166_checked

def box27919_14_gram125 : Tree 12 := .split 0 0x0 1 7 (-71794378605327) box27919_14_gram126 box27919_14_gram173
private theorem box27919_14_gram125_checked : box27919_14_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram125_run box27919_14_gram125_left_eq box27919_14_gram125_right_eq box27919_14_gram126_checked box27919_14_gram173_checked

def box27919_14_gram9 : Tree 12 := .split 0 0x0 3 7 (73184878968457) box27919_14_gram10 box27919_14_gram125
private theorem box27919_14_gram9_checked : box27919_14_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_14_gram9_run box27919_14_gram9_left_eq box27919_14_gram9_right_eq box27919_14_gram10_checked box27919_14_gram125_checked

def box27919_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-114810394951943) box27919_14_gram2 box27919_14_gram9
private theorem box27919_14_gram1_checked : box27919_14_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_14_gram1_run box27919_14_gram1_left_eq box27919_14_gram1_right_eq box27919_14_gram2_checked box27919_14_gram9_checked

def box27919_14_gram0 : Tree 12 := .split 2 0x92b5b152 3 7 (117591395678205) box27919_14_gram1 box27919_14_gram174
private theorem box27919_14_gram0_checked : box27919_14_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_start = true :=
  Tree.checkToFrom_split_eq box27919_14_gram0_run box27919_14_gram0_left_eq box27919_14_gram0_right_eq box27919_14_gram1_checked box27919_14_gram174_checked

def box27919_14 : CoherenceTree 12 := .box box27919_14_gram0

theorem box27919_14_checked : box27919_14.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27919_14_gram0)
    box27919_14_start_eq box27919_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
