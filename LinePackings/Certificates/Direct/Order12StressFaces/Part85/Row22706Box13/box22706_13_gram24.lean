module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box13.Bounds

/-! # Gram checks for row 22706 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051))).map Grid.toRows)
private def box22706_13_gram24_run0 : Option (Grid 12) := box22706_13_gram24_run0Rows.map Grid.ofRows
private theorem box22706_13_gram24_run0_eq : (box22706_13_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051)) = box22706_13_gram24_run0 := by decide +kernel

private theorem box22706_13_gram24_run : box22706_13_gram16_right.bind (run row22706Orientation.signs 3 0x6490a1544051) = box22706_13_gram24_run0 :=
  box22706_13_gram24_run0_eq

private def box22706_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram24_run0 0 0 0 5 (200919752232830) false).map Grid.toRows)
private def box22706_13_gram24_left : Option (Grid 12) := box22706_13_gram24_leftRows.map Grid.ofRows
private theorem box22706_13_gram24_left_eq : splitChild? row22706Orientation.signs box22706_13_gram24_run0 0 0 0 5 (200919752232830) false = box22706_13_gram24_left := by decide +kernel

private def box22706_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram24_run0 0 0 0 5 (200919752232830) true).map Grid.toRows)
private def box22706_13_gram24_right : Option (Grid 12) := box22706_13_gram24_rightRows.map Grid.ofRows
private theorem box22706_13_gram24_right_eq : splitChild? row22706Orientation.signs box22706_13_gram24_run0 0 0 0 5 (200919752232830) true = box22706_13_gram24_right := by decide +kernel

private def box22706_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram24_left.bind (run row22706Orientation.signs 27 0xb296b9a2a940b29692a390a3b9a2a940b2a692a390a3a253a341a940a64032106052753273514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_13_gram25_run0 : Option (Grid 12) := box22706_13_gram25_run0Rows.map Grid.ofRows
private theorem box22706_13_gram25_run0_eq : (box22706_13_gram24_left.bind (run row22706Orientation.signs 27 0xb296b9a2a940b29692a390a3b9a2a940b2a692a390a3a253a341a940a64032106052753273514351a051805140513250215065405310)) = box22706_13_gram25_run0 := by decide +kernel

private theorem box22706_13_gram25_run : box22706_13_gram24_left.bind (run row22706Orientation.signs 27 0xb296b9a2a940b29692a390a3b9a2a940b2a692a390a3a253a341a940a64032106052753273514351a051805140513250215065405310) = box22706_13_gram25_run0 :=
  box22706_13_gram25_run0_eq

private def box22706_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram25_run0 0 0 4 5 (87680479490134) false).map Grid.toRows)
private def box22706_13_gram25_left : Option (Grid 12) := box22706_13_gram25_leftRows.map Grid.ofRows
private theorem box22706_13_gram25_left_eq : splitChild? row22706Orientation.signs box22706_13_gram25_run0 0 0 4 5 (87680479490134) false = box22706_13_gram25_left := by decide +kernel

private def box22706_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram25_run0 0 0 4 5 (87680479490134) true).map Grid.toRows)
private def box22706_13_gram25_right : Option (Grid 12) := box22706_13_gram25_rightRows.map Grid.ofRows
private theorem box22706_13_gram25_right_eq : splitChild? row22706Orientation.signs box22706_13_gram25_run0 0 0 4 5 (87680479490134) true = box22706_13_gram25_right := by decide +kernel

private def box22706_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram25_left.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a06490a9409540a830b29692a390a3a253b9a2b3a26052a83275328271a051a3414250a9406540b29671a4a754a154a05491439043b9a276424351405164904250))).map Grid.toRows)
private def box22706_13_gram26_run0 : Option (Grid 12) := box22706_13_gram26_run0Rows.map Grid.ofRows
private theorem box22706_13_gram26_run0_eq : (box22706_13_gram25_left.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a06490a9409540a830b29692a390a3a253b9a2b3a26052a83275328271a051a3414250a9406540b29671a4a754a154a05491439043b9a276424351405164904250)) = box22706_13_gram26_run0 := by decide +kernel

private def box22706_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram26_run0.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a0))).map Grid.toRows)
private def box22706_13_gram26_run32 : Option (Grid 12) := box22706_13_gram26_run32Rows.map Grid.ofRows
private theorem box22706_13_gram26_run32_eq : (box22706_13_gram26_run0.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a0)) = box22706_13_gram26_run32 := by decide +kernel

private def box22706_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram26_run32.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a9406540))).map Grid.toRows)
private def box22706_13_gram26_run64 : Option (Grid 12) := box22706_13_gram26_run64Rows.map Grid.ofRows
private theorem box22706_13_gram26_run64_eq : (box22706_13_gram26_run32.bind (run row22706Orientation.signs 32 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a9406540)) = box22706_13_gram26_run64 := by decide +kernel

private def box22706_13_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram26_run64.bind (run row22706Orientation.signs 12 0xb08770b6b796b096b976b97497547654b472976295627532))).map Grid.toRows)
private def box22706_13_gram26_run96 : Option (Grid 12) := box22706_13_gram26_run96Rows.map Grid.ofRows
private theorem box22706_13_gram26_run96_eq : (box22706_13_gram26_run64.bind (run row22706Orientation.signs 12 0xb08770b6b796b096b976b97497547654b472976295627532)) = box22706_13_gram26_run96 := by decide +kernel

private theorem box22706_13_gram26_run : box22706_13_gram25_left.bind (run row22706Orientation.signs 108 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a06490a9409540a830b29692a390a3a253b9a2b3a26052a83275328271a051a3414250a9406540b29671a4a754a154a05491439043b9a276424351405164904250) = box22706_13_gram26_run96 :=
  run_from_eq row22706Orientation.signs 32 76 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a06490a9409540a830b29692a390a3a253b9a2b3a26052a83275328271a051a3414250a9406540b29671a4a754a154a05491439043b9a276424351405164904250 box22706_13_gram26_run0_eq (run_from_eq row22706Orientation.signs 32 44 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a0 box22706_13_gram26_run32_eq (run_from_eq row22706Orientation.signs 32 12 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a9406540 box22706_13_gram26_run64_eq (box22706_13_gram26_run96_eq)))

def box22706_13_gram26 : Tree 12 := .close 108 0xb08770b6b796b096b976b97497547654b47297629562753276b1b781b271b7616490b960b46073b8b2966175765492a390a36193b083b9a2b3a2b1a2b1828072635260527532813276b1b781b761b4a06490b460a940654082bab296617570a476547354915492a390a36193b083b9a2b1a2956263526052a83275326490a9409540654082bab2967354915492a390a3a253b9a292a032a06490a9409540a830b29692a390a3a253b9a2b3a26052a83275328271a051a3414250a9406540b29671a4a754a154a05491439043b9a276424351405164904250
private theorem box22706_13_gram26_checked : box22706_13_gram26.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram26_run (by decide +kernel)

private def box22706_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram25_right.bind (run row22706Orientation.signs 32 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296915492a390a3b083a253b9a2b3a29562764292a032a06490a940a830b29692a390a3a253b9a2a051a34132a04250a940b296a154a05491439043b9a243514051))).map Grid.toRows)
private def box22706_13_gram27_run0 : Option (Grid 12) := box22706_13_gram27_run0Rows.map Grid.ofRows
private theorem box22706_13_gram27_run0_eq : (box22706_13_gram25_right.bind (run row22706Orientation.signs 32 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296915492a390a3b083a253b9a2b3a29562764292a032a06490a940a830b29692a390a3a253b9a2a051a34132a04250a940b296a154a05491439043b9a243514051)) = box22706_13_gram27_run0 := by decide +kernel

private def box22706_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram27_run0.bind (run row22706Orientation.signs 32 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296))).map Grid.toRows)
private def box22706_13_gram27_run32 : Option (Grid 12) := box22706_13_gram27_run32Rows.map Grid.ofRows
private theorem box22706_13_gram27_run32_eq : (box22706_13_gram27_run0.bind (run row22706Orientation.signs 32 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296)) = box22706_13_gram27_run32 := by decide +kernel

private def box22706_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram27_run32.bind (run row22706Orientation.signs 30 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2))).map Grid.toRows)
private def box22706_13_gram27_run64 : Option (Grid 12) := box22706_13_gram27_run64Rows.map Grid.ofRows
private theorem box22706_13_gram27_run64_eq : (box22706_13_gram27_run32.bind (run row22706Orientation.signs 30 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2)) = box22706_13_gram27_run64 := by decide +kernel

private theorem box22706_13_gram27_run : box22706_13_gram25_right.bind (run row22706Orientation.signs 94 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296915492a390a3b083a253b9a2b3a29562764292a032a06490a940a830b29692a390a3a253b9a2a051a34132a04250a940b296a154a05491439043b9a243514051) = box22706_13_gram27_run64 :=
  run_from_eq row22706Orientation.signs 32 62 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296915492a390a3b083a253b9a2b3a29562764292a032a06490a940a830b29692a390a3a253b9a2a051a34132a04250a940b296a154a05491439043b9a243514051 box22706_13_gram27_run0_eq (run_from_eq row22706Orientation.signs 32 30 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296 box22706_13_gram27_run32_eq (box22706_13_gram27_run64_eq))

def box22706_13_gram27 : Tree 12 := .close 94 0x21b821b7b29671a4b974a754975492a3b182b472b172976295627532813276b1b781b2718271a94073b882b7b187b2966175765492a390a36193b9a2b3a2b1a276b1b781b721b4a06490a940654082bab29671a4a754915492a390a36193a253b9a2b1a2b0a263526052a832753232a06490a9409540654082bab296915492a390a3b083a253b9a2b3a29562764292a032a06490a940a830b29692a390a3a253b9a2a051a34132a04250a940b296a154a05491439043b9a243514051
private theorem box22706_13_gram27_checked : box22706_13_gram27.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram27_run (by decide +kernel)

def box22706_13_gram25 : Tree 12 := .split 27 0xb296b9a2a940b29692a390a3b9a2a940b2a692a390a3a253a341a940a64032106052753273514351a051805140513250215065405310 4 5 (87680479490134) box22706_13_gram26 box22706_13_gram27
private theorem box22706_13_gram25_checked : box22706_13_gram25.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram25_run box22706_13_gram25_left_eq box22706_13_gram25_right_eq box22706_13_gram26_checked box22706_13_gram27_checked

private def box22706_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram24_right.bind (run row22706Orientation.signs 7 0x92a3a253a351a051325021505310))).map Grid.toRows)
private def box22706_13_gram28_run0 : Option (Grid 12) := box22706_13_gram28_run0Rows.map Grid.ofRows
private theorem box22706_13_gram28_run0_eq : (box22706_13_gram24_right.bind (run row22706Orientation.signs 7 0x92a3a253a351a051325021505310)) = box22706_13_gram28_run0 := by decide +kernel

private theorem box22706_13_gram28_run : box22706_13_gram24_right.bind (run row22706Orientation.signs 7 0x92a3a253a351a051325021505310) = box22706_13_gram28_run0 :=
  box22706_13_gram28_run0_eq

private def box22706_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram28_run0 0 0 4 5 (87680479490134) false).map Grid.toRows)
private def box22706_13_gram28_left : Option (Grid 12) := box22706_13_gram28_leftRows.map Grid.ofRows
private theorem box22706_13_gram28_left_eq : splitChild? row22706Orientation.signs box22706_13_gram28_run0 0 0 4 5 (87680479490134) false = box22706_13_gram28_left := by decide +kernel

private def box22706_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram28_run0 0 0 4 5 (87680479490134) true).map Grid.toRows)
private def box22706_13_gram28_right : Option (Grid 12) := box22706_13_gram28_rightRows.map Grid.ofRows
private theorem box22706_13_gram28_right_eq : splitChild? row22706Orientation.signs box22706_13_gram28_run0 0 0 4 5 (87680479490134) true = box22706_13_gram28_right := by decide +kernel

private def box22706_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram28_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3b9a2b1a27532a940b296b9a2b29692a390a3a2532153b9a232a0a940b29692a390a3a253b9a2a051a34192a032a0a940b2a6a354a154a054904343514051a640))).map Grid.toRows)
private def box22706_13_gram29_run0 : Option (Grid 12) := box22706_13_gram29_run0Rows.map Grid.ofRows
private theorem box22706_13_gram29_run0_eq : (box22706_13_gram28_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3b9a2b1a27532a940b296b9a2b29692a390a3a2532153b9a232a0a940b29692a390a3a253b9a2a051a34192a032a0a940b2a6a354a154a054904343514051a640)) = box22706_13_gram29_run0 := by decide +kernel

private def box22706_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram29_run0.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3))).map Grid.toRows)
private def box22706_13_gram29_run32 : Option (Grid 12) := box22706_13_gram29_run32Rows.map Grid.ofRows
private theorem box22706_13_gram29_run32_eq : (box22706_13_gram29_run0.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3)) = box22706_13_gram29_run32 := by decide +kernel

private def box22706_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram29_run32.bind (run row22706Orientation.signs 14 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2))).map Grid.toRows)
private def box22706_13_gram29_run64 : Option (Grid 12) := box22706_13_gram29_run64Rows.map Grid.ofRows
private theorem box22706_13_gram29_run64_eq : (box22706_13_gram29_run32.bind (run row22706Orientation.signs 14 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2)) = box22706_13_gram29_run64 := by decide +kernel

private theorem box22706_13_gram29_run : box22706_13_gram28_left.bind (run row22706Orientation.signs 78 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3b9a2b1a27532a940b296b9a2b29692a390a3a2532153b9a232a0a940b29692a390a3a253b9a2a051a34192a032a0a940b2a6a354a154a054904343514051a640) = box22706_13_gram29_run64 :=
  run_from_eq row22706Orientation.signs 32 46 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3b9a2b1a27532a940b296b9a2b29692a390a3a2532153b9a232a0a940b29692a390a3a253b9a2a051a34192a032a0a940b2a6a354a154a054904343514051a640 box22706_13_gram29_run0_eq (run_from_eq row22706Orientation.signs 32 14 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3 box22706_13_gram29_run32_eq (box22706_13_gram29_run64_eq))

private def box22706_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram29_run64 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22706_13_gram29_left : Option (Grid 12) := box22706_13_gram29_leftRows.map Grid.ofRows
private theorem box22706_13_gram29_left_eq : splitChild? row22706Orientation.signs box22706_13_gram29_run64 0 0 0 5 (204939869034201) false = box22706_13_gram29_left := by decide +kernel

private def box22706_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram29_run64 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22706_13_gram29_right : Option (Grid 12) := box22706_13_gram29_rightRows.map Grid.ofRows
private theorem box22706_13_gram29_right_eq : splitChild? row22706Orientation.signs box22706_13_gram29_run64 0 0 0 5 (204939869034201) true = box22706_13_gram29_right := by decide +kernel

private def box22706_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram29_left.bind (run row22706Orientation.signs 25 0xb3a2b38282b1b2718271b721a321321021b8b29692a3a25381b2b9a2b1a2b18282b1b781b2718271a351b721325021505310))).map Grid.toRows)
private def box22706_13_gram30_run0 : Option (Grid 12) := box22706_13_gram30_run0Rows.map Grid.ofRows
private theorem box22706_13_gram30_run0_eq : (box22706_13_gram29_left.bind (run row22706Orientation.signs 25 0xb3a2b38282b1b2718271b721a321321021b8b29692a3a25381b2b9a2b1a2b18282b1b781b2718271a351b721325021505310)) = box22706_13_gram30_run0 := by decide +kernel

private theorem box22706_13_gram30_run : box22706_13_gram29_left.bind (run row22706Orientation.signs 25 0xb3a2b38282b1b2718271b721a321321021b8b29692a3a25381b2b9a2b1a2b18282b1b781b2718271a351b721325021505310) = box22706_13_gram30_run0 :=
  box22706_13_gram30_run0_eq

def box22706_13_gram30 : Tree 12 := .close 25 0xb3a2b38282b1b2718271b721a321321021b8b29692a3a25381b2b9a2b1a2b18282b1b781b2718271a351b721325021505310
private theorem box22706_13_gram30_checked : box22706_13_gram30.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram30_run (by decide +kernel)

private def box22706_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram29_right.bind (run row22706Orientation.signs 16 0x321032b821b8b29692a3a253b9a2b3a2b1a2b2718271a351b721325021505310))).map Grid.toRows)
private def box22706_13_gram31_run0 : Option (Grid 12) := box22706_13_gram31_run0Rows.map Grid.ofRows
private theorem box22706_13_gram31_run0_eq : (box22706_13_gram29_right.bind (run row22706Orientation.signs 16 0x321032b821b8b29692a3a253b9a2b3a2b1a2b2718271a351b721325021505310)) = box22706_13_gram31_run0 := by decide +kernel

private theorem box22706_13_gram31_run : box22706_13_gram29_right.bind (run row22706Orientation.signs 16 0x321032b821b8b29692a3a253b9a2b3a2b1a2b2718271a351b721325021505310) = box22706_13_gram31_run0 :=
  box22706_13_gram31_run0_eq

def box22706_13_gram31 : Tree 12 := .close 16 0x321032b821b8b29692a3a253b9a2b3a2b1a2b2718271a351b721325021505310
private theorem box22706_13_gram31_checked : box22706_13_gram31.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram31_run (by decide +kernel)

def box22706_13_gram29 : Tree 12 := .split 78 0xb296b9a2b1a2b781b271b721b296b9a2b1a2b781b271b296b9a2b1a2b781b271b721a940b296b9a2b1a2b271b781b29671a4a75492a390a3b9a2b1a27532a94073b8b29692a390a3b9a2b3a2b781b721a940b29671a4a75492a390a3b9a2b1a27532a940b296b9a2b29692a390a3a2532153b9a232a0a940b29692a390a3a253b9a2a051a34192a032a0a940b2a6a354a154a054904343514051a640 0 5 (204939869034201) box22706_13_gram30 box22706_13_gram31
private theorem box22706_13_gram29_checked : box22706_13_gram29.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box22706_13_gram29_run box22706_13_gram29_left_eq box22706_13_gram29_right_eq box22706_13_gram30_checked box22706_13_gram31_checked

private def box22706_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram28_right.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940b29692a390a3b9a2a940b29692a390a3a2532153b9a2753232a0a940b29692a390a3a253b9a2a351a051a34192a032a0a940b2a6a154a054904343514051a640))).map Grid.toRows)
private def box22706_13_gram32_run0 : Option (Grid 12) := box22706_13_gram32_run0Rows.map Grid.ofRows
private theorem box22706_13_gram32_run0_eq : (box22706_13_gram28_right.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940b29692a390a3b9a2a940b29692a390a3a2532153b9a2753232a0a940b29692a390a3a253b9a2a351a051a34192a032a0a940b2a6a154a054904343514051a640)) = box22706_13_gram32_run0 := by decide +kernel

private def box22706_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram32_run0.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940))).map Grid.toRows)
private def box22706_13_gram32_run32 : Option (Grid 12) := box22706_13_gram32_run32Rows.map Grid.ofRows
private theorem box22706_13_gram32_run32_eq : (box22706_13_gram32_run0.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940)) = box22706_13_gram32_run32 := by decide +kernel

private def box22706_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram32_run32.bind (run row22706Orientation.signs 2 0xb296b9a2))).map Grid.toRows)
private def box22706_13_gram32_run64 : Option (Grid 12) := box22706_13_gram32_run64Rows.map Grid.ofRows
private theorem box22706_13_gram32_run64_eq : (box22706_13_gram32_run32.bind (run row22706Orientation.signs 2 0xb296b9a2)) = box22706_13_gram32_run64 := by decide +kernel

private theorem box22706_13_gram32_run : box22706_13_gram28_right.bind (run row22706Orientation.signs 66 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940b29692a390a3b9a2a940b29692a390a3a2532153b9a2753232a0a940b29692a390a3a253b9a2a351a051a34192a032a0a940b2a6a154a054904343514051a640) = box22706_13_gram32_run64 :=
  run_from_eq row22706Orientation.signs 32 34 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940b29692a390a3b9a2a940b29692a390a3a2532153b9a2753232a0a940b29692a390a3a253b9a2a351a051a34192a032a0a940b2a6a154a054904343514051a640 box22706_13_gram32_run0_eq (run_from_eq row22706Orientation.signs 32 2 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940 box22706_13_gram32_run32_eq (box22706_13_gram32_run64_eq))

private def box22706_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram32_run64 0 0 0 5 (204939869034201) false).map Grid.toRows)
private def box22706_13_gram32_left : Option (Grid 12) := box22706_13_gram32_leftRows.map Grid.ofRows
private theorem box22706_13_gram32_left_eq : splitChild? row22706Orientation.signs box22706_13_gram32_run64 0 0 0 5 (204939869034201) false = box22706_13_gram32_left := by decide +kernel

private def box22706_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_13_gram32_run64 0 0 0 5 (204939869034201) true).map Grid.toRows)
private def box22706_13_gram32_right : Option (Grid 12) := box22706_13_gram32_rightRows.map Grid.ofRows
private theorem box22706_13_gram32_right_eq : splitChild? row22706Orientation.signs box22706_13_gram32_run64 0 0 0 5 (204939869034201) true = box22706_13_gram32_right := by decide +kernel

private def box22706_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram32_left.bind (run row22706Orientation.signs 11 0x21b8b29692a3a253b9a2b2718271a351325021505310))).map Grid.toRows)
private def box22706_13_gram33_run0 : Option (Grid 12) := box22706_13_gram33_run0Rows.map Grid.ofRows
private theorem box22706_13_gram33_run0_eq : (box22706_13_gram32_left.bind (run row22706Orientation.signs 11 0x21b8b29692a3a253b9a2b2718271a351325021505310)) = box22706_13_gram33_run0 := by decide +kernel

private theorem box22706_13_gram33_run : box22706_13_gram32_left.bind (run row22706Orientation.signs 11 0x21b8b29692a3a253b9a2b2718271a351325021505310) = box22706_13_gram33_run0 :=
  box22706_13_gram33_run0_eq

def box22706_13_gram33 : Tree 12 := .close 11 0x21b8b29692a3a253b9a2b2718271a351325021505310
private theorem box22706_13_gram33_checked : box22706_13_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box22706_13_gram33_run (by decide +kernel)

private def box22706_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_13_gram32_right.bind (run row22706Orientation.signs 9 0x21b8b29692a3b9a2b2718271a35121505310))).map Grid.toRows)
private def box22706_13_gram34_run0 : Option (Grid 12) := box22706_13_gram34_run0Rows.map Grid.ofRows
private theorem box22706_13_gram34_run0_eq : (box22706_13_gram32_right.bind (run row22706Orientation.signs 9 0x21b8b29692a3b9a2b2718271a35121505310)) = box22706_13_gram34_run0 := by decide +kernel

private theorem box22706_13_gram34_run : box22706_13_gram32_right.bind (run row22706Orientation.signs 9 0x21b8b29692a3b9a2b2718271a35121505310) = box22706_13_gram34_run0 :=
  box22706_13_gram34_run0_eq

def box22706_13_gram34 : Tree 12 := .close 9 0x21b8b29692a3b9a2b2718271a35121505310
private theorem box22706_13_gram34_checked : box22706_13_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box22706_13_gram34_run (by decide +kernel)

def box22706_13_gram32 : Tree 12 := .split 66 0xb296b9a2b1a2b781b271b29671a4a754b9a2b1a27532b781b271a94073b8b296b9a2b3a2b1a2b781b271b721b296b9a2b1a2b781b29671a4a75492a390a3b9a2b1a2a940b29692a390a3b9a2a940b29692a390a3a2532153b9a2753232a0a940b29692a390a3a253b9a2a351a051a34192a032a0a940b2a6a154a054904343514051a640 0 5 (204939869034201) box22706_13_gram33 box22706_13_gram34
private theorem box22706_13_gram32_checked : box22706_13_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram32_run box22706_13_gram32_left_eq box22706_13_gram32_right_eq box22706_13_gram33_checked box22706_13_gram34_checked

def box22706_13_gram28 : Tree 12 := .split 7 0x92a3a253a351a051325021505310 4 5 (87680479490134) box22706_13_gram29 box22706_13_gram32
private theorem box22706_13_gram28_checked : box22706_13_gram28.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram28_run box22706_13_gram28_left_eq box22706_13_gram28_right_eq box22706_13_gram29_checked box22706_13_gram32_checked

def box22706_13_gram24 : Tree 12 := .split 3 0x6490a1544051 0 5 (200919752232830) box22706_13_gram25 box22706_13_gram28
theorem box22706_13_gram24_checked : box22706_13_gram24.checkToFrom row22706Orientation.signs (fun _ => false) box22706_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box22706_13_gram24_run box22706_13_gram24_left_eq box22706_13_gram24_right_eq box22706_13_gram25_checked box22706_13_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
