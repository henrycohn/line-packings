module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

/-! # Gram checks for row 21932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram16_left.bind (run row21932Orientation.signs 1 0x4372))).map Grid.toRows)
private def box21932_13_gram17_run0 : Option (Grid 12) := box21932_13_gram17_run0Rows.map Grid.ofRows
private theorem box21932_13_gram17_run0_eq : (box21932_13_gram16_left.bind (run row21932Orientation.signs 1 0x4372)) = box21932_13_gram17_run0 := by decide +kernel

private theorem box21932_13_gram17_run : box21932_13_gram16_left.bind (run row21932Orientation.signs 1 0x4372) = box21932_13_gram17_run0 :=
  box21932_13_gram17_run0_eq

private def box21932_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram17_run0 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21932_13_gram17_left : Option (Grid 12) := box21932_13_gram17_leftRows.map Grid.ofRows
private theorem box21932_13_gram17_left_eq : splitChild? row21932Orientation.signs box21932_13_gram17_run0 0 0 1 2 (71708405539838) false = box21932_13_gram17_left := by decide +kernel

private def box21932_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram17_run0 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21932_13_gram17_right : Option (Grid 12) := box21932_13_gram17_rightRows.map Grid.ofRows
private theorem box21932_13_gram17_right_eq : splitChild? row21932Orientation.signs box21932_13_gram17_run0 0 0 1 2 (71708405539838) true = box21932_13_gram17_right := by decide +kernel

private def box21932_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram17_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_13_gram18_run0 : Option (Grid 12) := box21932_13_gram18_run0Rows.map Grid.ofRows
private theorem box21932_13_gram18_run0_eq : (box21932_13_gram17_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_13_gram18_run0 := by decide +kernel

private theorem box21932_13_gram18_run : box21932_13_gram17_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_13_gram18_run0 :=
  box21932_13_gram18_run0_eq

def box21932_13_gram18 : Tree 12 := .close 2 0x10323251
private theorem box21932_13_gram18_checked : box21932_13_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram18_run (by decide +kernel)

private def box21932_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram17_right.bind (run row21932Orientation.signs 4 0x5431403143213210))).map Grid.toRows)
private def box21932_13_gram19_run0 : Option (Grid 12) := box21932_13_gram19_run0Rows.map Grid.ofRows
private theorem box21932_13_gram19_run0_eq : (box21932_13_gram17_right.bind (run row21932Orientation.signs 4 0x5431403143213210)) = box21932_13_gram19_run0 := by decide +kernel

private theorem box21932_13_gram19_run : box21932_13_gram17_right.bind (run row21932Orientation.signs 4 0x5431403143213210) = box21932_13_gram19_run0 :=
  box21932_13_gram19_run0_eq

private def box21932_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram19_run0 0 0 2 4 (-96509098713246) false).map Grid.toRows)
private def box21932_13_gram19_left : Option (Grid 12) := box21932_13_gram19_leftRows.map Grid.ofRows
private theorem box21932_13_gram19_left_eq : splitChild? row21932Orientation.signs box21932_13_gram19_run0 0 0 2 4 (-96509098713246) false = box21932_13_gram19_left := by decide +kernel

private def box21932_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram19_run0 0 0 2 4 (-96509098713246) true).map Grid.toRows)
private def box21932_13_gram19_right : Option (Grid 12) := box21932_13_gram19_rightRows.map Grid.ofRows
private theorem box21932_13_gram19_right_eq : splitChild? row21932Orientation.signs box21932_13_gram19_run0 0 0 2 4 (-96509098713246) true = box21932_13_gram19_right := by decide +kernel

private def box21932_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram19_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424321))).map Grid.toRows)
private def box21932_13_gram20_run0 : Option (Grid 12) := box21932_13_gram20_run0Rows.map Grid.ofRows
private theorem box21932_13_gram20_run0_eq : (box21932_13_gram19_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424321)) = box21932_13_gram20_run0 := by decide +kernel

private theorem box21932_13_gram20_run : box21932_13_gram19_left.bind (run row21932Orientation.signs 12 0xa2749764716461429460a743617260727642714270424321) = box21932_13_gram20_run0 :=
  box21932_13_gram20_run0_eq

private def box21932_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram20_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21932_13_gram20_left : Option (Grid 12) := box21932_13_gram20_leftRows.map Grid.ofRows
private theorem box21932_13_gram20_left_eq : splitChild? row21932Orientation.signs box21932_13_gram20_run0 0 0 1 2 (79316586079542) false = box21932_13_gram20_left := by decide +kernel

private def box21932_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram20_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21932_13_gram20_right : Option (Grid 12) := box21932_13_gram20_rightRows.map Grid.ofRows
private theorem box21932_13_gram20_right_eq : splitChild? row21932Orientation.signs box21932_13_gram20_run0 0 0 1 2 (79316586079542) true = box21932_13_gram20_right := by decide +kernel

private def box21932_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram20_left.bind (run row21932Orientation.signs 32 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a532753281328032987186718271a960976094609510a674a274716486939163a743a2439243a043904363726072a34273426142a0427042813282715421732153214321502140213210))).map Grid.toRows)
private def box21932_13_gram21_run0 : Option (Grid 12) := box21932_13_gram21_run0Rows.map Grid.ofRows
private theorem box21932_13_gram21_run0_eq : (box21932_13_gram20_left.bind (run row21932Orientation.signs 32 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a532753281328032987186718271a960976094609510a674a274716486939163a743a2439243a043904363726072a34273426142a0427042813282715421732153214321502140213210)) = box21932_13_gram21_run0 := by decide +kernel

private def box21932_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram21_run0.bind (run row21932Orientation.signs 32 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a5327532813280329871))).map Grid.toRows)
private def box21932_13_gram21_run32 : Option (Grid 12) := box21932_13_gram21_run32Rows.map Grid.ofRows
private theorem box21932_13_gram21_run32_eq : (box21932_13_gram21_run0.bind (run row21932Orientation.signs 32 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a5327532813280329871)) = box21932_13_gram21_run32 := by decide +kernel

private def box21932_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram21_run32.bind (run row21932Orientation.signs 21 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a960))).map Grid.toRows)
private def box21932_13_gram21_run64 : Option (Grid 12) := box21932_13_gram21_run64Rows.map Grid.ofRows
private theorem box21932_13_gram21_run64_eq : (box21932_13_gram21_run32.bind (run row21932Orientation.signs 21 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a960)) = box21932_13_gram21_run64 := by decide +kernel

private theorem box21932_13_gram21_run : box21932_13_gram20_left.bind (run row21932Orientation.signs 85 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a532753281328032987186718271a960976094609510a674a274716486939163a743a2439243a043904363726072a34273426142a0427042813282715421732153214321502140213210) = box21932_13_gram21_run64 :=
  run_from_eq row21932Orientation.signs 32 53 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a532753281328032987186718271a960976094609510a674a274716486939163a743a2439243a043904363726072a34273426142a0427042813282715421732153214321502140213210 box21932_13_gram21_run0_eq (run_from_eq row21932Orientation.signs 32 21 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a5327532813280329871 box21932_13_gram21_run32_eq (box21932_13_gram21_run64_eq))

def box21932_13_gram21 : Tree 12 := .close 85 0x9276769492649753945395baa5b9a9b5a532a960a24095baa5b9a9b5a054a96095baa5b9a9b5a054a96095baa5b9a9b5a054a960a5b9a086a9b580328271a960a5b9a086a9b5a5328132803286718271a960a5b9a086a9b5869395439762a342a532753281328032987186718271a960976094609510a674a274716486939163a743a2439243a043904363726072a34273426142a0427042813282715421732153214321502140213210
private theorem box21932_13_gram21_checked : box21932_13_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram21_run (by decide +kernel)

private def box21932_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram20_right.bind (run row21932Orientation.signs 32 0xa960a0868032867182718693813298718271a532813282719764a3428132827197609460a674a27471649163a743a243637260726142a0427042753281328271823140317321532143213210))).map Grid.toRows)
private def box21932_13_gram22_run0 : Option (Grid 12) := box21932_13_gram22_run0Rows.map Grid.ofRows
private theorem box21932_13_gram22_run0_eq : (box21932_13_gram20_right.bind (run row21932Orientation.signs 32 0xa960a0868032867182718693813298718271a532813282719764a3428132827197609460a674a27471649163a743a243637260726142a0427042753281328271823140317321532143213210)) = box21932_13_gram22_run0 := by decide +kernel

private def box21932_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram22_run0.bind (run row21932Orientation.signs 6 0xa960a0868032867182718693))).map Grid.toRows)
private def box21932_13_gram22_run32 : Option (Grid 12) := box21932_13_gram22_run32Rows.map Grid.ofRows
private theorem box21932_13_gram22_run32_eq : (box21932_13_gram22_run0.bind (run row21932Orientation.signs 6 0xa960a0868032867182718693)) = box21932_13_gram22_run32 := by decide +kernel

private theorem box21932_13_gram22_run : box21932_13_gram20_right.bind (run row21932Orientation.signs 38 0xa960a0868032867182718693813298718271a532813282719764a3428132827197609460a674a27471649163a743a243637260726142a0427042753281328271823140317321532143213210) = box21932_13_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0xa960a0868032867182718693813298718271a532813282719764a3428132827197609460a674a27471649163a743a243637260726142a0427042753281328271823140317321532143213210 box21932_13_gram22_run0_eq (box21932_13_gram22_run32_eq)

private def box21932_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram22_run32 0 0 2 4 (-101425299185454) false).map Grid.toRows)
private def box21932_13_gram22_left : Option (Grid 12) := box21932_13_gram22_leftRows.map Grid.ofRows
private theorem box21932_13_gram22_left_eq : splitChild? row21932Orientation.signs box21932_13_gram22_run32 0 0 2 4 (-101425299185454) false = box21932_13_gram22_left := by decide +kernel

private def box21932_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram22_run32 0 0 2 4 (-101425299185454) true).map Grid.toRows)
private def box21932_13_gram22_right : Option (Grid 12) := box21932_13_gram22_rightRows.map Grid.ofRows
private theorem box21932_13_gram22_right_eq : splitChild? row21932Orientation.signs box21932_13_gram22_run32 0 0 2 4 (-101425299185454) true = box21932_13_gram22_right := by decide +kernel

private def box21932_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram22_left.bind (run row21932Orientation.signs 32 0x9153539291529251924095baa5b9a9b59573a53295719761a9609460a5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042403154214321))).map Grid.toRows)
private def box21932_13_gram23_run0 : Option (Grid 12) := box21932_13_gram23_run0Rows.map Grid.ofRows
private theorem box21932_13_gram23_run0_eq : (box21932_13_gram22_left.bind (run row21932Orientation.signs 32 0x9153539291529251924095baa5b9a9b59573a53295719761a9609460a5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042403154214321)) = box21932_13_gram23_run0 := by decide +kernel

private def box21932_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram23_run0.bind (run row21932Orientation.signs 2 0x91535392))).map Grid.toRows)
private def box21932_13_gram23_run32 : Option (Grid 12) := box21932_13_gram23_run32Rows.map Grid.ofRows
private theorem box21932_13_gram23_run32_eq : (box21932_13_gram23_run0.bind (run row21932Orientation.signs 2 0x91535392)) = box21932_13_gram23_run32 := by decide +kernel

private theorem box21932_13_gram23_run : box21932_13_gram22_left.bind (run row21932Orientation.signs 34 0x9153539291529251924095baa5b9a9b59573a53295719761a9609460a5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042403154214321) = box21932_13_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x9153539291529251924095baa5b9a9b59573a53295719761a9609460a5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042403154214321 box21932_13_gram23_run0_eq (box21932_13_gram23_run32_eq)

def box21932_13_gram23 : Tree 12 := .close 34 0x9153539291529251924095baa5b9a9b59573a53295719761a9609460a5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042403154214321
private theorem box21932_13_gram23_checked : box21932_13_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram23_run (by decide +kernel)

private def box21932_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram22_right.bind (run row21932Orientation.signs 32 0x97649753945395baa5b9a9b59573a53275329761a960946095baa5b9a086a9b5a674a2747164957391639543a24390438672637260727642a342734261427042403154214321))).map Grid.toRows)
private def box21932_13_gram24_run0 : Option (Grid 12) := box21932_13_gram24_run0Rows.map Grid.ofRows
private theorem box21932_13_gram24_run0_eq : (box21932_13_gram22_right.bind (run row21932Orientation.signs 32 0x97649753945395baa5b9a9b59573a53275329761a960946095baa5b9a086a9b5a674a2747164957391639543a24390438672637260727642a342734261427042403154214321)) = box21932_13_gram24_run0 := by decide +kernel

private def box21932_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram24_run0.bind (run row21932Orientation.signs 3 0x976497539453))).map Grid.toRows)
private def box21932_13_gram24_run32 : Option (Grid 12) := box21932_13_gram24_run32Rows.map Grid.ofRows
private theorem box21932_13_gram24_run32_eq : (box21932_13_gram24_run0.bind (run row21932Orientation.signs 3 0x976497539453)) = box21932_13_gram24_run32 := by decide +kernel

private theorem box21932_13_gram24_run : box21932_13_gram22_right.bind (run row21932Orientation.signs 35 0x97649753945395baa5b9a9b59573a53275329761a960946095baa5b9a086a9b5a674a2747164957391639543a24390438672637260727642a342734261427042403154214321) = box21932_13_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0x97649753945395baa5b9a9b59573a53275329761a960946095baa5b9a086a9b5a674a2747164957391639543a24390438672637260727642a342734261427042403154214321 box21932_13_gram24_run0_eq (box21932_13_gram24_run32_eq)

def box21932_13_gram24 : Tree 12 := .close 35 0x97649753945395baa5b9a9b59573a53275329761a960946095baa5b9a086a9b5a674a2747164957391639543a24390438672637260727642a342734261427042403154214321
private theorem box21932_13_gram24_checked : box21932_13_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram24_run (by decide +kernel)

def box21932_13_gram22 : Tree 12 := .split 38 0xa960a0868032867182718693813298718271a532813282719764a3428132827197609460a674a27471649163a743a243637260726142a0427042753281328271823140317321532143213210 2 4 (-101425299185454) box21932_13_gram23 box21932_13_gram24
private theorem box21932_13_gram22_checked : box21932_13_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram22_run box21932_13_gram22_left_eq box21932_13_gram22_right_eq box21932_13_gram23_checked box21932_13_gram24_checked

def box21932_13_gram20 : Tree 12 := .split 12 0xa2749764716461429460a743617260727642714270424321 1 2 (79316586079542) box21932_13_gram21 box21932_13_gram22
private theorem box21932_13_gram20_checked : box21932_13_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram20_run box21932_13_gram20_left_eq box21932_13_gram20_right_eq box21932_13_gram21_checked box21932_13_gram22_checked

private def box21932_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram19_right.bind (run row21932Orientation.signs 13 0x9762946071649243904361429460617260727642704243214021))).map Grid.toRows)
private def box21932_13_gram25_run0 : Option (Grid 12) := box21932_13_gram25_run0Rows.map Grid.ofRows
private theorem box21932_13_gram25_run0_eq : (box21932_13_gram19_right.bind (run row21932Orientation.signs 13 0x9762946071649243904361429460617260727642704243214021)) = box21932_13_gram25_run0 := by decide +kernel

private theorem box21932_13_gram25_run : box21932_13_gram19_right.bind (run row21932Orientation.signs 13 0x9762946071649243904361429460617260727642704243214021) = box21932_13_gram25_run0 :=
  box21932_13_gram25_run0_eq

private def box21932_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram25_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21932_13_gram25_left : Option (Grid 12) := box21932_13_gram25_leftRows.map Grid.ofRows
private theorem box21932_13_gram25_left_eq : splitChild? row21932Orientation.signs box21932_13_gram25_run0 0 0 1 2 (79316586079542) false = box21932_13_gram25_left := by decide +kernel

private def box21932_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram25_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21932_13_gram25_right : Option (Grid 12) := box21932_13_gram25_rightRows.map Grid.ofRows
private theorem box21932_13_gram25_right_eq : splitChild? row21932Orientation.signs box21932_13_gram25_run0 0 0 1 2 (79316586079542) true = box21932_13_gram25_right := by decide +kernel

private def box21932_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram25_left.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086a784849395438672a042753284328132803298718671827197609460a674a2747164a74391439043867273426142813282715421732153214321502140213210))).map Grid.toRows)
private def box21932_13_gram26_run0 : Option (Grid 12) := box21932_13_gram26_run0Rows.map Grid.ofRows
private theorem box21932_13_gram26_run0_eq : (box21932_13_gram25_left.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086a784849395438672a042753284328132803298718671827197609460a674a2747164a74391439043867273426142813282715421732153214321502140213210)) = box21932_13_gram26_run0 := by decide +kernel

private def box21932_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram26_run0.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086))).map Grid.toRows)
private def box21932_13_gram26_run32 : Option (Grid 12) := box21932_13_gram26_run32Rows.map Grid.ofRows
private theorem box21932_13_gram26_run32_eq : (box21932_13_gram26_run0.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086)) = box21932_13_gram26_run32 := by decide +kernel

private def box21932_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram26_run32.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587))).map Grid.toRows)
private def box21932_13_gram26_run64 : Option (Grid 12) := box21932_13_gram26_run64Rows.map Grid.ofRows
private theorem box21932_13_gram26_run64_eq : (box21932_13_gram26_run32.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587)) = box21932_13_gram26_run64 := by decide +kernel

private def box21932_13_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram26_run64.bind (run row21932Orientation.signs 10 0xa5b9a587a9b5a674a274a054a732a960a240a5b9))).map Grid.toRows)
private def box21932_13_gram26_run96 : Option (Grid 12) := box21932_13_gram26_run96Rows.map Grid.ofRows
private theorem box21932_13_gram26_run96_eq : (box21932_13_gram26_run64.bind (run row21932Orientation.signs 10 0xa5b9a587a9b5a674a274a054a732a960a240a5b9)) = box21932_13_gram26_run96 := by decide +kernel

private theorem box21932_13_gram26_run : box21932_13_gram25_left.bind (run row21932Orientation.signs 106 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086a784849395438672a042753284328132803298718671827197609460a674a2747164a74391439043867273426142813282715421732153214321502140213210) = box21932_13_gram26_run96 :=
  run_from_eq row21932Orientation.signs 32 74 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086a784849395438672a042753284328132803298718671827197609460a674a2747164a74391439043867273426142813282715421732153214321502140213210 box21932_13_gram26_run0_eq (run_from_eq row21932Orientation.signs 32 42 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086 box21932_13_gram26_run32_eq (run_from_eq row21932Orientation.signs 32 10 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587 box21932_13_gram26_run64_eq (box21932_13_gram26_run96_eq)))

private def box21932_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram26_run96 0 0 2 4 (-91592898241038) false).map Grid.toRows)
private def box21932_13_gram26_left : Option (Grid 12) := box21932_13_gram26_leftRows.map Grid.ofRows
private theorem box21932_13_gram26_left_eq : splitChild? row21932Orientation.signs box21932_13_gram26_run96 0 0 2 4 (-91592898241038) false = box21932_13_gram26_left := by decide +kernel

private def box21932_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram26_run96 0 0 2 4 (-91592898241038) true).map Grid.toRows)
private def box21932_13_gram26_right : Option (Grid 12) := box21932_13_gram26_rightRows.map Grid.ofRows
private theorem box21932_13_gram26_right_eq : splitChild? row21932Orientation.signs box21932_13_gram26_run96 0 0 2 4 (-91592898241038) true = box21932_13_gram26_right := by decide +kernel

private def box21932_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram26_left.bind (run row21932Orientation.signs 32 0x30a990a6a396a096a9b5a674a754a354a0549543a532a9609460a24095baa5b9a9b5a674a274a05495439043637260727642a342a0427042a532542143214021a960a240))).map Grid.toRows)
private def box21932_13_gram27_run0 : Option (Grid 12) := box21932_13_gram27_run0Rows.map Grid.ofRows
private theorem box21932_13_gram27_run0_eq : (box21932_13_gram26_left.bind (run row21932Orientation.signs 32 0x30a990a6a396a096a9b5a674a754a354a0549543a532a9609460a24095baa5b9a9b5a674a274a05495439043637260727642a342a0427042a532542143214021a960a240)) = box21932_13_gram27_run0 := by decide +kernel

private def box21932_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram27_run0.bind (run row21932Orientation.signs 2 0x30a990a6))).map Grid.toRows)
private def box21932_13_gram27_run32 : Option (Grid 12) := box21932_13_gram27_run32Rows.map Grid.ofRows
private theorem box21932_13_gram27_run32_eq : (box21932_13_gram27_run0.bind (run row21932Orientation.signs 2 0x30a990a6)) = box21932_13_gram27_run32 := by decide +kernel

private theorem box21932_13_gram27_run : box21932_13_gram26_left.bind (run row21932Orientation.signs 34 0x30a990a6a396a096a9b5a674a754a354a0549543a532a9609460a24095baa5b9a9b5a674a274a05495439043637260727642a342a0427042a532542143214021a960a240) = box21932_13_gram27_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x30a990a6a396a096a9b5a674a754a354a0549543a532a9609460a24095baa5b9a9b5a674a274a05495439043637260727642a342a0427042a532542143214021a960a240 box21932_13_gram27_run0_eq (box21932_13_gram27_run32_eq)

def box21932_13_gram27 : Tree 12 := .close 34 0x30a990a6a396a096a9b5a674a754a354a0549543a532a9609460a24095baa5b9a9b5a674a274a05495439043637260727642a342a0427042a532542143214021a960a240
private theorem box21932_13_gram27_checked : box21932_13_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram27_run (by decide +kernel)

private def box21932_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram26_right.bind (run row21932Orientation.signs 25 0x40a9a096a9b5a0549543a532a9609460a24095baa5b9a9b5a674a274a0549543904360727642a3427042542143214021a960))).map Grid.toRows)
private def box21932_13_gram28_run0 : Option (Grid 12) := box21932_13_gram28_run0Rows.map Grid.ofRows
private theorem box21932_13_gram28_run0_eq : (box21932_13_gram26_right.bind (run row21932Orientation.signs 25 0x40a9a096a9b5a0549543a532a9609460a24095baa5b9a9b5a674a274a0549543904360727642a3427042542143214021a960)) = box21932_13_gram28_run0 := by decide +kernel

private theorem box21932_13_gram28_run : box21932_13_gram26_right.bind (run row21932Orientation.signs 25 0x40a9a096a9b5a0549543a532a9609460a24095baa5b9a9b5a674a274a0549543904360727642a3427042542143214021a960) = box21932_13_gram28_run0 :=
  box21932_13_gram28_run0_eq

def box21932_13_gram28 : Tree 12 := .close 25 0x40a9a096a9b5a0549543a532a9609460a24095baa5b9a9b5a674a274a0549543904360727642a3427042542143214021a960
private theorem box21932_13_gram28_checked : box21932_13_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram28_run (by decide +kernel)

def box21932_13_gram26 : Tree 12 := .split 106 0xa5b9a587a9b5a674a274a054a732a960a240a5b9a9b5a054a960a5b9a587a9b5a054a342a04285328271a960a5b9a9b5a674a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a674a054a940a5b9a587a086a9b5a042853284328132803286718271a960a5b9a587a086a784a674a274853284328132803286718271a9409540a086a784849395438672a042753284328132803298718671827197609460a674a2747164a74391439043867273426142813282715421732153214321502140213210 2 4 (-91592898241038) box21932_13_gram27 box21932_13_gram28
private theorem box21932_13_gram26_checked : box21932_13_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram26_run box21932_13_gram26_left_eq box21932_13_gram26_right_eq box21932_13_gram27_checked box21932_13_gram28_checked

private def box21932_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram25_right.bind (run row21932Orientation.signs 20 0x80328671827186728132827181328271a274a7437342714261428132827173215321432150213210))).map Grid.toRows)
private def box21932_13_gram29_run0 : Option (Grid 12) := box21932_13_gram29_run0Rows.map Grid.ofRows
private theorem box21932_13_gram29_run0_eq : (box21932_13_gram25_right.bind (run row21932Orientation.signs 20 0x80328671827186728132827181328271a274a7437342714261428132827173215321432150213210)) = box21932_13_gram29_run0 := by decide +kernel

private theorem box21932_13_gram29_run : box21932_13_gram25_right.bind (run row21932Orientation.signs 20 0x80328671827186728132827181328271a274a7437342714261428132827173215321432150213210) = box21932_13_gram29_run0 :=
  box21932_13_gram29_run0_eq

private def box21932_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram29_run0 0 0 2 4 (-91592898241038) false).map Grid.toRows)
private def box21932_13_gram29_left : Option (Grid 12) := box21932_13_gram29_leftRows.map Grid.ofRows
private theorem box21932_13_gram29_left_eq : splitChild? row21932Orientation.signs box21932_13_gram29_run0 0 0 2 4 (-91592898241038) false = box21932_13_gram29_left := by decide +kernel

private def box21932_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram29_run0 0 0 2 4 (-91592898241038) true).map Grid.toRows)
private def box21932_13_gram29_right : Option (Grid 12) := box21932_13_gram29_rightRows.map Grid.ofRows
private theorem box21932_13_gram29_right_eq : splitChild? row21932Orientation.signs box21932_13_gram29_run0 0 0 2 4 (-91592898241038) true = box21932_13_gram29_right := by decide +kernel

private def box21932_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram29_left.bind (run row21932Orientation.signs 32 0xa352a251a5b9a396a9b5a154a532a96095baa5b9a086a9b595739543a342a142a5327532803286718271a96097609460a086a674a2747164a24390438672637260727642a34273426142a0427042542143214021))).map Grid.toRows)
private def box21932_13_gram30_run0 : Option (Grid 12) := box21932_13_gram30_run0Rows.map Grid.ofRows
private theorem box21932_13_gram30_run0_eq : (box21932_13_gram29_left.bind (run row21932Orientation.signs 32 0xa352a251a5b9a396a9b5a154a532a96095baa5b9a086a9b595739543a342a142a5327532803286718271a96097609460a086a674a2747164a24390438672637260727642a34273426142a0427042542143214021)) = box21932_13_gram30_run0 := by decide +kernel

private def box21932_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram30_run0.bind (run row21932Orientation.signs 10 0xa352a251a5b9a396a9b5a154a532a96095baa5b9))).map Grid.toRows)
private def box21932_13_gram30_run32 : Option (Grid 12) := box21932_13_gram30_run32Rows.map Grid.ofRows
private theorem box21932_13_gram30_run32_eq : (box21932_13_gram30_run0.bind (run row21932Orientation.signs 10 0xa352a251a5b9a396a9b5a154a532a96095baa5b9)) = box21932_13_gram30_run32 := by decide +kernel

private theorem box21932_13_gram30_run : box21932_13_gram29_left.bind (run row21932Orientation.signs 42 0xa352a251a5b9a396a9b5a154a532a96095baa5b9a086a9b595739543a342a142a5327532803286718271a96097609460a086a674a2747164a24390438672637260727642a34273426142a0427042542143214021) = box21932_13_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 10 0xa352a251a5b9a396a9b5a154a532a96095baa5b9a086a9b595739543a342a142a5327532803286718271a96097609460a086a674a2747164a24390438672637260727642a34273426142a0427042542143214021 box21932_13_gram30_run0_eq (box21932_13_gram30_run32_eq)

def box21932_13_gram30 : Tree 12 := .close 42 0xa352a251a5b9a396a9b5a154a532a96095baa5b9a086a9b595739543a342a142a5327532803286718271a96097609460a086a674a2747164a24390438672637260727642a34273426142a0427042542143214021
private theorem box21932_13_gram30_checked : box21932_13_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram30_run (by decide +kernel)

private def box21932_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram29_right.bind (run row21932Orientation.signs 32 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573954390439762a342a042a5327532803286718271a960976094609260a086a674a274a24392439043637260727642a342734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_13_gram31_run0 : Option (Grid 12) := box21932_13_gram31_run0Rows.map Grid.ofRows
private theorem box21932_13_gram31_run0_eq : (box21932_13_gram29_right.bind (run row21932Orientation.signs 32 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573954390439762a342a042a5327532803286718271a960976094609260a086a674a274a24392439043637260727642a342734271426142a0427042542143214021)) = box21932_13_gram31_run0 := by decide +kernel

private def box21932_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram31_run0.bind (run row21932Orientation.signs 25 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573))).map Grid.toRows)
private def box21932_13_gram31_run32 : Option (Grid 12) := box21932_13_gram31_run32Rows.map Grid.ofRows
private theorem box21932_13_gram31_run32_eq : (box21932_13_gram31_run0.bind (run row21932Orientation.signs 25 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573)) = box21932_13_gram31_run32 := by decide +kernel

private theorem box21932_13_gram31_run : box21932_13_gram29_right.bind (run row21932Orientation.signs 57 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573954390439762a342a042a5327532803286718271a960976094609260a086a674a274a24392439043637260727642a342734271426142a0427042542143214021) = box21932_13_gram31_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573954390439762a342a042a5327532803286718271a960976094609260a086a674a274a24392439043637260727642a342734271426142a0427042542143214021 box21932_13_gram31_run0_eq (box21932_13_gram31_run32_eq)

def box21932_13_gram31 : Tree 12 := .close 57 0x30a990a6a396a096a9b5a674a754a354a054a532a960a24095baa5b9a9b5a0549543a532a960946095baa5b9a086a9b59573954390439762a342a042a5327532803286718271a960976094609260a086a674a274a24392439043637260727642a342734271426142a0427042542143214021
private theorem box21932_13_gram31_checked : box21932_13_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram31_run (by decide +kernel)

def box21932_13_gram29 : Tree 12 := .split 20 0x80328671827186728132827181328271a274a7437342714261428132827173215321432150213210 2 4 (-91592898241038) box21932_13_gram30 box21932_13_gram31
private theorem box21932_13_gram29_checked : box21932_13_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram29_run box21932_13_gram29_left_eq box21932_13_gram29_right_eq box21932_13_gram30_checked box21932_13_gram31_checked

def box21932_13_gram25 : Tree 12 := .split 13 0x9762946071649243904361429460617260727642704243214021 1 2 (79316586079542) box21932_13_gram26 box21932_13_gram29
private theorem box21932_13_gram25_checked : box21932_13_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram25_run box21932_13_gram25_left_eq box21932_13_gram25_right_eq box21932_13_gram26_checked box21932_13_gram29_checked

def box21932_13_gram19 : Tree 12 := .split 4 0x5431403143213210 2 4 (-96509098713246) box21932_13_gram20 box21932_13_gram25
private theorem box21932_13_gram19_checked : box21932_13_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram19_run box21932_13_gram19_left_eq box21932_13_gram19_right_eq box21932_13_gram20_checked box21932_13_gram25_checked

def box21932_13_gram17 : Tree 12 := .split 1 0x4372 1 2 (71708405539838) box21932_13_gram18 box21932_13_gram19
theorem box21932_13_gram17_checked : box21932_13_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram17_run box21932_13_gram17_left_eq box21932_13_gram17_right_eq box21932_13_gram18_checked box21932_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
