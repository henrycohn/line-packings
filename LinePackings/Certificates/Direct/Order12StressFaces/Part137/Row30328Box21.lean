module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram181
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram238
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram246
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram273
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram288
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram300
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram308
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram323
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram329
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram357
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram376
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram385
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram396
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram403
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram446
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram460
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram477
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram494
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram495
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.box30328_21_gram506

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_21_gram12 : Tree 12 := .split 4 0x3270a1b572a5ba75 0 5 (93538505663265) box30328_21_gram13 box30328_21_gram32
private theorem box30328_21_gram12_checked : box30328_21_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram12_run box30328_21_gram12_left_eq box30328_21_gram12_right_eq box30328_21_gram13_checked box30328_21_gram32_checked

def box30328_21_gram11 : Tree 12 := .split 1 0x7230 5 7 (-165823544513198) box30328_21_gram12 box30328_21_gram59
private theorem box30328_21_gram11_checked : box30328_21_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram11_run box30328_21_gram11_left_eq box30328_21_gram11_right_eq box30328_21_gram12_checked box30328_21_gram59_checked

def box30328_21_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (70675871172963) box30328_21_gram6 box30328_21_gram11
private theorem box30328_21_gram5_checked : box30328_21_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram5_run box30328_21_gram5_left_eq box30328_21_gram5_right_eq box30328_21_gram6_checked box30328_21_gram11_checked

def box30328_21_gram3 : Tree 12 := .split 0 0x0 0 5 (70675871172963) box30328_21_gram4 box30328_21_gram5
private theorem box30328_21_gram3_checked : box30328_21_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram3_run box30328_21_gram3_left_eq box30328_21_gram3_right_eq box30328_21_gram4_checked box30328_21_gram5_checked

def box30328_21_gram2 : Tree 12 := .split 0 0x0 5 7 (-123795410911621) box30328_21_gram3 box30328_21_gram72
private theorem box30328_21_gram2_checked : box30328_21_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram2_run box30328_21_gram2_left_eq box30328_21_gram2_right_eq box30328_21_gram3_checked box30328_21_gram72_checked

def box30328_21_gram81 : Tree 12 := .split 1 0x8073 5 7 (-165823544513198) box30328_21_gram82 box30328_21_gram105
private theorem box30328_21_gram81_checked : box30328_21_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram81_run box30328_21_gram81_left_eq box30328_21_gram81_right_eq box30328_21_gram82_checked box30328_21_gram105_checked

def box30328_21_gram80 : Tree 12 := .split 0 0x0 0 7 (162126409134170) box30328_21_gram81 box30328_21_gram130
private theorem box30328_21_gram80_checked : box30328_21_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram80_run box30328_21_gram80_left_eq box30328_21_gram80_right_eq box30328_21_gram81_checked box30328_21_gram130_checked

def box30328_21_gram78 : Tree 12 := .split 0 0x0 0 5 (70675871172963) box30328_21_gram79 box30328_21_gram80
private theorem box30328_21_gram78_checked : box30328_21_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram78_run box30328_21_gram78_left_eq box30328_21_gram78_right_eq box30328_21_gram79_checked box30328_21_gram80_checked

def box30328_21_gram77 : Tree 12 := .split 13 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-123795410911621) box30328_21_gram78 box30328_21_gram131
private theorem box30328_21_gram77_checked : box30328_21_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram77_run box30328_21_gram77_left_eq box30328_21_gram77_right_eq box30328_21_gram78_checked box30328_21_gram131_checked

def box30328_21_gram1 : Tree 12 := .split 1 0xb051 0 7 (116401140153567) box30328_21_gram2 box30328_21_gram77
private theorem box30328_21_gram1_checked : box30328_21_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram1_run box30328_21_gram1_left_eq box30328_21_gram1_right_eq box30328_21_gram2_checked box30328_21_gram77_checked

def box30328_21_gram167 : Tree 12 := .split 0 0x0 0 5 (139263774643868) box30328_21_gram168 box30328_21_gram181
private theorem box30328_21_gram167_checked : box30328_21_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram166_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram167_run box30328_21_gram167_left_eq box30328_21_gram167_right_eq box30328_21_gram168_checked box30328_21_gram181_checked

def box30328_21_gram198 : Tree 12 := .split 1 0x7230 0 5 (139263774643868) box30328_21_gram199 box30328_21_gram224
private theorem box30328_21_gram198_checked : box30328_21_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram166_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram198_run box30328_21_gram198_left_eq box30328_21_gram198_right_eq box30328_21_gram199_checked box30328_21_gram224_checked

def box30328_21_gram166 : Tree 12 := .split 0 0x0 0 7 (93538505663265) box30328_21_gram167 box30328_21_gram198
private theorem box30328_21_gram166_checked : box30328_21_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram166_run box30328_21_gram166_left_eq box30328_21_gram166_right_eq box30328_21_gram167_checked box30328_21_gram198_checked

def box30328_21_gram245 : Tree 12 := .split 2 0xa0737230 0 5 (139263774643868) box30328_21_gram246 box30328_21_gram253
private theorem box30328_21_gram245_checked : box30328_21_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram237_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram245_run box30328_21_gram245_left_eq box30328_21_gram245_right_eq box30328_21_gram246_checked box30328_21_gram253_checked

def box30328_21_gram237 : Tree 12 := .split 1 0x65a7 0 7 (93538505663265) box30328_21_gram238 box30328_21_gram245
private theorem box30328_21_gram237_checked : box30328_21_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram237_run box30328_21_gram237_left_eq box30328_21_gram237_right_eq box30328_21_gram238_checked box30328_21_gram245_checked

def box30328_21_gram165 : Tree 12 := .split 0 0x0 5 7 (-165823544513198) box30328_21_gram166 box30328_21_gram237
private theorem box30328_21_gram165_checked : box30328_21_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram165_run box30328_21_gram165_left_eq box30328_21_gram165_right_eq box30328_21_gram166_checked box30328_21_gram237_checked

def box30328_21_gram145 : Tree 12 := .split 0 0x0 0 7 (70675871172963) box30328_21_gram146 box30328_21_gram165
private theorem box30328_21_gram145_checked : box30328_21_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram145_run box30328_21_gram145_left_eq box30328_21_gram145_right_eq box30328_21_gram146_checked box30328_21_gram165_checked

def box30328_21_gram272 : Tree 12 := .split 5 0xa05172b5a1b5b2a5ba75 0 5 (184989043624472) box30328_21_gram273 box30328_21_gram288
private theorem box30328_21_gram272_checked : box30328_21_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram271_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram272_run box30328_21_gram272_left_eq box30328_21_gram272_right_eq box30328_21_gram273_checked box30328_21_gram288_checked

def box30328_21_gram315 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram316 box30328_21_gram323
private theorem box30328_21_gram315_checked : box30328_21_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram307_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram315_run box30328_21_gram315_left_eq box30328_21_gram315_right_eq box30328_21_gram316_checked box30328_21_gram323_checked

def box30328_21_gram307 : Tree 12 := .split 2 0x61202150 0 7 (47813236682661) box30328_21_gram308 box30328_21_gram315
private theorem box30328_21_gram307_checked : box30328_21_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram307_run box30328_21_gram307_left_eq box30328_21_gram307_right_eq box30328_21_gram308_checked box30328_21_gram315_checked

def box30328_21_gram299 : Tree 12 := .split 0 0x0 0 5 (184989043624472) box30328_21_gram300 box30328_21_gram307
private theorem box30328_21_gram299_checked : box30328_21_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram271_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram299_run box30328_21_gram299_left_eq box30328_21_gram299_right_eq box30328_21_gram300_checked box30328_21_gram307_checked

def box30328_21_gram271 : Tree 12 := .split 0 0x0 5 7 (-165823544513198) box30328_21_gram272 box30328_21_gram299
private theorem box30328_21_gram271_checked : box30328_21_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram270_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram271_run box30328_21_gram271_left_eq box30328_21_gram271_right_eq box30328_21_gram272_checked box30328_21_gram299_checked

def box30328_21_gram345 : Tree 12 := .split 0 0x0 0 7 (93538505663265) box30328_21_gram346 box30328_21_gram357
private theorem box30328_21_gram345_checked : box30328_21_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram345_run box30328_21_gram345_left_eq box30328_21_gram345_right_eq box30328_21_gram346_checked box30328_21_gram357_checked

def box30328_21_gram375 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram376 box30328_21_gram385
private theorem box30328_21_gram375_checked : box30328_21_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram375_run box30328_21_gram375_left_eq box30328_21_gram375_right_eq box30328_21_gram376_checked box30328_21_gram385_checked

def box30328_21_gram374 : Tree 12 := .split 0 0x0 0 7 (93538505663265) box30328_21_gram375 box30328_21_gram396
private theorem box30328_21_gram374_checked : box30328_21_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram374_run box30328_21_gram374_left_eq box30328_21_gram374_right_eq box30328_21_gram375_checked box30328_21_gram396_checked

def box30328_21_gram344 : Tree 12 := .split 0 0x0 0 5 (184989043624472) box30328_21_gram345 box30328_21_gram374
private theorem box30328_21_gram344_checked : box30328_21_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram344_run box30328_21_gram344_left_eq box30328_21_gram344_right_eq box30328_21_gram345_checked box30328_21_gram374_checked

def box30328_21_gram328 : Tree 12 := .split 1 0xa073 5 7 (-165823544513198) box30328_21_gram329 box30328_21_gram344
private theorem box30328_21_gram328_checked : box30328_21_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram270_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram328_run box30328_21_gram328_left_eq box30328_21_gram328_right_eq box30328_21_gram329_checked box30328_21_gram344_checked

def box30328_21_gram270 : Tree 12 := .split 0 0x0 0 7 (70675871172963) box30328_21_gram271 box30328_21_gram328
private theorem box30328_21_gram270_checked : box30328_21_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram270_run box30328_21_gram270_left_eq box30328_21_gram270_right_eq box30328_21_gram271_checked box30328_21_gram328_checked

def box30328_21_gram144 : Tree 12 := .split 0 0x0 0 5 (162126409134170) box30328_21_gram145 box30328_21_gram270
private theorem box30328_21_gram144_checked : box30328_21_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram144_run box30328_21_gram144_left_eq box30328_21_gram144_right_eq box30328_21_gram145_checked box30328_21_gram270_checked

def box30328_21_gram143 : Tree 12 := .split 0 0x0 5 7 (-123795410911621) box30328_21_gram144 box30328_21_gram403
private theorem box30328_21_gram143_checked : box30328_21_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram143_run box30328_21_gram143_left_eq box30328_21_gram143_right_eq box30328_21_gram144_checked box30328_21_gram403_checked

def box30328_21_gram459 : Tree 12 := .split 1 0x65a7 0 5 (139263774643868) box30328_21_gram460 box30328_21_gram477
private theorem box30328_21_gram459_checked : box30328_21_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram445_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram459_run box30328_21_gram459_left_eq box30328_21_gram459_right_eq box30328_21_gram460_checked box30328_21_gram477_checked

def box30328_21_gram445 : Tree 12 := .split 1 0x8073 5 7 (-165823544513198) box30328_21_gram446 box30328_21_gram459
private theorem box30328_21_gram445_checked : box30328_21_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram444_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram445_run box30328_21_gram445_left_eq box30328_21_gram445_right_eq box30328_21_gram446_checked box30328_21_gram459_checked

def box30328_21_gram444 : Tree 12 := .split 0 0x0 0 7 (162126409134170) box30328_21_gram445 box30328_21_gram494
private theorem box30328_21_gram444_checked : box30328_21_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram443_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram444_run box30328_21_gram444_left_eq box30328_21_gram444_right_eq box30328_21_gram445_checked box30328_21_gram494_checked

def box30328_21_gram443 : Tree 12 := .split 0 0x0 0 5 (162126409134170) box30328_21_gram444 box30328_21_gram495
private theorem box30328_21_gram443_checked : box30328_21_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram442_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram443_run box30328_21_gram443_left_eq box30328_21_gram443_right_eq box30328_21_gram444_checked box30328_21_gram495_checked

def box30328_21_gram442 : Tree 12 := .split 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230 5 7 (-123795410911621) box30328_21_gram443 box30328_21_gram506
private theorem box30328_21_gram442_checked : box30328_21_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram442_run box30328_21_gram442_left_eq box30328_21_gram442_right_eq box30328_21_gram443_checked box30328_21_gram506_checked

def box30328_21_gram142 : Tree 12 := .split 0 0x0 0 7 (116401140153567) box30328_21_gram143 box30328_21_gram442
private theorem box30328_21_gram142_checked : box30328_21_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram142_run box30328_21_gram142_left_eq box30328_21_gram142_right_eq box30328_21_gram143_checked box30328_21_gram442_checked

def box30328_21_gram0 : Tree 12 := .split 3 0x65a263a254b1 0 5 (116401140153567) box30328_21_gram1 box30328_21_gram142
private theorem box30328_21_gram0_checked : box30328_21_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_start = true :=
  Tree.checkToFrom_split_eq box30328_21_gram0_run box30328_21_gram0_left_eq box30328_21_gram0_right_eq box30328_21_gram1_checked box30328_21_gram142_checked

def box30328_21 : CoherenceTree 12 := .box box30328_21_gram0

theorem box30328_21_checked : box30328_21.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (207666960161307, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (207666960161307, 207851678114774)) (t := box30328_21_gram0)
    box30328_21_start_eq box30328_21_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
