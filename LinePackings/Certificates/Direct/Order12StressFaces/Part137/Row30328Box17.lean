module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram211
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram249
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram268
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram289
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram304
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram311
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram352
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram372
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram389
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram406
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram407
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.box30328_17_gram420

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_17_gram9 : Tree 12 := .split 0 0x0 5 7 (-164132024820103) box30328_17_gram10 box30328_17_gram39
private theorem box30328_17_gram9_checked : box30328_17_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram9_run box30328_17_gram9_left_eq box30328_17_gram9_right_eq box30328_17_gram10_checked box30328_17_gram39_checked

def box30328_17_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (68858685215994) box30328_17_gram6 box30328_17_gram9
private theorem box30328_17_gram5_checked : box30328_17_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram5_run box30328_17_gram5_left_eq box30328_17_gram5_right_eq box30328_17_gram6_checked box30328_17_gram9_checked

def box30328_17_gram3 : Tree 12 := .split 0 0x0 0 5 (68858685215994) box30328_17_gram4 box30328_17_gram5
private theorem box30328_17_gram3_checked : box30328_17_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram3_run box30328_17_gram3_left_eq box30328_17_gram3_right_eq box30328_17_gram4_checked box30328_17_gram5_checked

def box30328_17_gram2 : Tree 12 := .split 0 0x0 5 7 (-121151243339297) box30328_17_gram3 box30328_17_gram52
private theorem box30328_17_gram2_checked : box30328_17_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram2_run box30328_17_gram2_left_eq box30328_17_gram2_right_eq box30328_17_gram3_checked box30328_17_gram52_checked

def box30328_17_gram59 : Tree 12 := .split 1 0x8073 5 7 (-164132024820103) box30328_17_gram60 box30328_17_gram77
private theorem box30328_17_gram59_checked : box30328_17_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram59_run box30328_17_gram59_left_eq box30328_17_gram59_right_eq box30328_17_gram60_checked box30328_17_gram77_checked

def box30328_17_gram58 : Tree 12 := .split 0 0x0 0 7 (161028099272603) box30328_17_gram59 box30328_17_gram92
private theorem box30328_17_gram58_checked : box30328_17_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram58_run box30328_17_gram58_left_eq box30328_17_gram58_right_eq box30328_17_gram59_checked box30328_17_gram92_checked

def box30328_17_gram56 : Tree 12 := .split 8 0x72a6a67272a6a67272a6a67272a6a672 0 5 (68858685215994) box30328_17_gram57 box30328_17_gram58
private theorem box30328_17_gram56_checked : box30328_17_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram56_run box30328_17_gram56_left_eq box30328_17_gram56_right_eq box30328_17_gram57_checked box30328_17_gram58_checked

def box30328_17_gram55 : Tree 12 := .split 6 0x72a6a67272a6a073a6727230 5 7 (-121151243339297) box30328_17_gram56 box30328_17_gram93
private theorem box30328_17_gram55_checked : box30328_17_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram55_run box30328_17_gram55_left_eq box30328_17_gram55_right_eq box30328_17_gram56_checked box30328_17_gram93_checked

def box30328_17_gram1 : Tree 12 := .split 1 0xb051 0 7 (114943392244299) box30328_17_gram2 box30328_17_gram55
private theorem box30328_17_gram1_checked : box30328_17_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram1_run box30328_17_gram1_left_eq box30328_17_gram1_right_eq box30328_17_gram2_checked box30328_17_gram55_checked

def box30328_17_gram125 : Tree 12 := .split 0 0x0 0 5 (137985745758451) box30328_17_gram126 box30328_17_gram139
private theorem box30328_17_gram125_checked : box30328_17_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram125_run box30328_17_gram125_left_eq box30328_17_gram125_right_eq box30328_17_gram126_checked box30328_17_gram139_checked

def box30328_17_gram150 : Tree 12 := .split 1 0x7230 0 5 (137985745758451) box30328_17_gram151 box30328_17_gram168
private theorem box30328_17_gram150_checked : box30328_17_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram124_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram150_run box30328_17_gram150_left_eq box30328_17_gram150_right_eq box30328_17_gram151_checked box30328_17_gram168_checked

def box30328_17_gram124 : Tree 12 := .split 2 0xa1b5ba75 0 7 (91901038730146) box30328_17_gram125 box30328_17_gram150
private theorem box30328_17_gram124_checked : box30328_17_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram124_run box30328_17_gram124_left_eq box30328_17_gram124_right_eq box30328_17_gram125_checked box30328_17_gram150_checked

def box30328_17_gram123 : Tree 12 := .split 0 0x0 5 7 (-164132024820103) box30328_17_gram124 box30328_17_gram183
private theorem box30328_17_gram123_checked : box30328_17_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram123_run box30328_17_gram123_left_eq box30328_17_gram123_right_eq box30328_17_gram124_checked box30328_17_gram183_checked

def box30328_17_gram107 : Tree 12 := .split 0 0x0 0 7 (68858685215994) box30328_17_gram108 box30328_17_gram123
private theorem box30328_17_gram107_checked : box30328_17_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram107_run box30328_17_gram107_left_eq box30328_17_gram107_right_eq box30328_17_gram108_checked box30328_17_gram123_checked

def box30328_17_gram210 : Tree 12 := .split 6 0xa05172b5a1b571b5b2a5ba75 0 5 (184070452786755) box30328_17_gram211 box30328_17_gram220
private theorem box30328_17_gram210_checked : box30328_17_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram209_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram210_run box30328_17_gram210_left_eq box30328_17_gram210_right_eq box30328_17_gram211_checked box30328_17_gram220_checked

def box30328_17_gram209 : Tree 12 := .split 0 0x0 5 7 (-164132024820103) box30328_17_gram210 box30328_17_gram229
private theorem box30328_17_gram209_checked : box30328_17_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram209_run box30328_17_gram209_left_eq box30328_17_gram209_right_eq box30328_17_gram210_checked box30328_17_gram229_checked

def box30328_17_gram267 : Tree 12 := .split 1 0x2150 0 7 (91901038730146) box30328_17_gram268 box30328_17_gram275
private theorem box30328_17_gram267_checked : box30328_17_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram267_run box30328_17_gram267_left_eq box30328_17_gram267_right_eq box30328_17_gram268_checked box30328_17_gram275_checked

def box30328_17_gram288 : Tree 12 := .split 0 0x0 0 7 (91901038730146) box30328_17_gram289 box30328_17_gram304
private theorem box30328_17_gram288_checked : box30328_17_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram266_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram288_run box30328_17_gram288_left_eq box30328_17_gram288_right_eq box30328_17_gram289_checked box30328_17_gram304_checked

def box30328_17_gram266 : Tree 12 := .split 0 0x0 0 5 (184070452786755) box30328_17_gram267 box30328_17_gram288
private theorem box30328_17_gram266_checked : box30328_17_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram248_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram266_run box30328_17_gram266_left_eq box30328_17_gram266_right_eq box30328_17_gram267_checked box30328_17_gram288_checked

def box30328_17_gram248 : Tree 12 := .split 1 0xa073 5 7 (-164132024820103) box30328_17_gram249 box30328_17_gram266
private theorem box30328_17_gram248_checked : box30328_17_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram248_run box30328_17_gram248_left_eq box30328_17_gram248_right_eq box30328_17_gram249_checked box30328_17_gram266_checked

def box30328_17_gram208 : Tree 12 := .split 0 0x0 0 7 (68858685215994) box30328_17_gram209 box30328_17_gram248
private theorem box30328_17_gram208_checked : box30328_17_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram208_run box30328_17_gram208_left_eq box30328_17_gram208_right_eq box30328_17_gram209_checked box30328_17_gram248_checked

def box30328_17_gram106 : Tree 12 := .split 0 0x0 0 5 (161028099272603) box30328_17_gram107 box30328_17_gram208
private theorem box30328_17_gram106_checked : box30328_17_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram106_run box30328_17_gram106_left_eq box30328_17_gram106_right_eq box30328_17_gram107_checked box30328_17_gram208_checked

def box30328_17_gram105 : Tree 12 := .split 0 0x0 5 7 (-121151243339297) box30328_17_gram106 box30328_17_gram311
private theorem box30328_17_gram105_checked : box30328_17_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram105_run box30328_17_gram105_left_eq box30328_17_gram105_right_eq box30328_17_gram106_checked box30328_17_gram311_checked

def box30328_17_gram371 : Tree 12 := .split 1 0x65a7 0 5 (137985745758451) box30328_17_gram372 box30328_17_gram389
private theorem box30328_17_gram371_checked : box30328_17_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram351_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram371_run box30328_17_gram371_left_eq box30328_17_gram371_right_eq box30328_17_gram372_checked box30328_17_gram389_checked

def box30328_17_gram351 : Tree 12 := .split 1 0x8073 5 7 (-164132024820103) box30328_17_gram352 box30328_17_gram371
private theorem box30328_17_gram351_checked : box30328_17_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram350_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram351_run box30328_17_gram351_left_eq box30328_17_gram351_right_eq box30328_17_gram352_checked box30328_17_gram371_checked

def box30328_17_gram350 : Tree 12 := .split 0 0x0 0 7 (161028099272603) box30328_17_gram351 box30328_17_gram406
private theorem box30328_17_gram350_checked : box30328_17_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram349_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram350_run box30328_17_gram350_left_eq box30328_17_gram350_right_eq box30328_17_gram351_checked box30328_17_gram406_checked

def box30328_17_gram349 : Tree 12 := .split 8 0x72a6a67272a6a67272a6a67272a6a672 0 5 (161028099272603) box30328_17_gram350 box30328_17_gram407
private theorem box30328_17_gram349_checked : box30328_17_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram348_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram349_run box30328_17_gram349_left_eq box30328_17_gram349_right_eq box30328_17_gram350_checked box30328_17_gram407_checked

def box30328_17_gram348 : Tree 12 := .split 4 0x72a6a073a6727230 5 7 (-121151243339297) box30328_17_gram349 box30328_17_gram420
private theorem box30328_17_gram348_checked : box30328_17_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram348_run box30328_17_gram348_left_eq box30328_17_gram348_right_eq box30328_17_gram349_checked box30328_17_gram420_checked

def box30328_17_gram104 : Tree 12 := .split 0 0x0 0 7 (114943392244299) box30328_17_gram105 box30328_17_gram348
private theorem box30328_17_gram104_checked : box30328_17_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram104_run box30328_17_gram104_left_eq box30328_17_gram104_right_eq box30328_17_gram105_checked box30328_17_gram348_checked

def box30328_17_gram0 : Tree 12 := .split 4 0x729692a665a26320 0 5 (114943392244299) box30328_17_gram1 box30328_17_gram104
private theorem box30328_17_gram0_checked : box30328_17_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_start = true :=
  Tree.checkToFrom_split_eq box30328_17_gram0_run box30328_17_gram0_left_eq box30328_17_gram0_right_eq box30328_17_gram1_checked box30328_17_gram104_checked

def box30328_17 : CoherenceTree 12 := .box box30328_17_gram0

theorem box30328_17_checked : box30328_17.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206928088347442, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206928088347442, 207112806300908)) (t := box30328_17_gram0)
    box30328_17_start_eq box30328_17_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
