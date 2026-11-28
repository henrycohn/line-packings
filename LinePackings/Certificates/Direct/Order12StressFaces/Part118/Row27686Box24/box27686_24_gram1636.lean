module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram1636_run : box27686_24_gram1635_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1635_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1635_left

private def box27686_24_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1635_left 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1636_left : Option (Grid 12) := box27686_24_gram1636_leftRows.map Grid.ofRows
private theorem box27686_24_gram1636_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1635_left 0 0 1 7 (-94769787918477) false = box27686_24_gram1636_left := by decide +kernel

private def box27686_24_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1635_left 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1636_right : Option (Grid 12) := box27686_24_gram1636_rightRows.map Grid.ofRows
private theorem box27686_24_gram1636_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1635_left 0 0 1 7 (-94769787918477) true = box27686_24_gram1636_right := by decide +kernel

private def box27686_24_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1636_left.bind (run row27686Orientation.signs 7 0x50739741954175a3917354717031))).map Grid.toRows)
private def box27686_24_gram1637_run0 : Option (Grid 12) := box27686_24_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1637_run0_eq : (box27686_24_gram1636_left.bind (run row27686Orientation.signs 7 0x50739741954175a3917354717031)) = box27686_24_gram1637_run0 := by decide +kernel

private theorem box27686_24_gram1637_run : box27686_24_gram1636_left.bind (run row27686Orientation.signs 7 0x50739741954175a3917354717031) = box27686_24_gram1637_run0 :=
  box27686_24_gram1637_run0_eq

private def box27686_24_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1637_run0 0 0 1 10 (180754920877867) false).map Grid.toRows)
private def box27686_24_gram1637_left : Option (Grid 12) := box27686_24_gram1637_leftRows.map Grid.ofRows
private theorem box27686_24_gram1637_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1637_run0 0 0 1 10 (180754920877867) false = box27686_24_gram1637_left := by decide +kernel

private def box27686_24_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1637_run0 0 0 1 10 (180754920877867) true).map Grid.toRows)
private def box27686_24_gram1637_right : Option (Grid 12) := box27686_24_gram1637_rightRows.map Grid.ofRows
private theorem box27686_24_gram1637_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1637_run0 0 0 1 10 (180754920877867) true = box27686_24_gram1637_right := by decide +kernel

private def box27686_24_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1637_left.bind (run row27686Orientation.signs 21 0x984080a38493a03140318471a3419840923084a743a787a381a380a387a182a180a1a471a051a0313270))).map Grid.toRows)
private def box27686_24_gram1638_run0 : Option (Grid 12) := box27686_24_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1638_run0_eq : (box27686_24_gram1637_left.bind (run row27686Orientation.signs 21 0x984080a38493a03140318471a3419840923084a743a787a381a380a387a182a180a1a471a051a0313270)) = box27686_24_gram1638_run0 := by decide +kernel

private theorem box27686_24_gram1638_run : box27686_24_gram1637_left.bind (run row27686Orientation.signs 21 0x984080a38493a03140318471a3419840923084a743a787a381a380a387a182a180a1a471a051a0313270) = box27686_24_gram1638_run0 :=
  box27686_24_gram1638_run0_eq

private def box27686_24_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1638_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram1638_left : Option (Grid 12) := box27686_24_gram1638_leftRows.map Grid.ofRows
private theorem box27686_24_gram1638_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1638_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1638_left := by decide +kernel

private def box27686_24_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1638_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram1638_right : Option (Grid 12) := box27686_24_gram1638_rightRows.map Grid.ofRows
private theorem box27686_24_gram1638_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1638_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1638_right := by decide +kernel

private def box27686_24_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1638_left.bind (run row27686Orientation.signs 6 0xa273403132a043a787a3a273))).map Grid.toRows)
private def box27686_24_gram1639_run0 : Option (Grid 12) := box27686_24_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1639_run0_eq : (box27686_24_gram1638_left.bind (run row27686Orientation.signs 6 0xa273403132a043a787a3a273)) = box27686_24_gram1639_run0 := by decide +kernel

private theorem box27686_24_gram1639_run : box27686_24_gram1638_left.bind (run row27686Orientation.signs 6 0xa273403132a043a787a3a273) = box27686_24_gram1639_run0 :=
  box27686_24_gram1639_run0_eq

private def box27686_24_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1639_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1639_left : Option (Grid 12) := box27686_24_gram1639_leftRows.map Grid.ofRows
private theorem box27686_24_gram1639_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1639_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1639_left := by decide +kernel

private def box27686_24_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1639_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1639_right : Option (Grid 12) := box27686_24_gram1639_rightRows.map Grid.ofRows
private theorem box27686_24_gram1639_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1639_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1639_right := by decide +kernel

private def box27686_24_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1639_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a390a38793b193ba83a9739873a273537132a09740b3a8b39887a375a381a390a3a983a9739873a2739173a073a341403132a0a94098409740a471537143717031))).map Grid.toRows)
private def box27686_24_gram1640_run0 : Option (Grid 12) := box27686_24_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1640_run0_eq : (box27686_24_gram1639_left.bind (run row27686Orientation.signs 32 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a390a38793b193ba83a9739873a273537132a09740b3a8b39887a375a381a390a3a983a9739873a2739173a073a341403132a0a94098409740a471537143717031)) = box27686_24_gram1640_run0 := by decide +kernel

private def box27686_24_gram1640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1640_run0.bind (run row27686Orientation.signs 25 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a3))).map Grid.toRows)
private def box27686_24_gram1640_run32 : Option (Grid 12) := box27686_24_gram1640_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1640_run32_eq : (box27686_24_gram1640_run0.bind (run row27686Orientation.signs 25 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a3)) = box27686_24_gram1640_run32 := by decide +kernel

private theorem box27686_24_gram1640_run : box27686_24_gram1639_left.bind (run row27686Orientation.signs 57 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a390a38793b193ba83a9739873a273537132a09740b3a8b39887a375a381a390a3a983a9739873a2739173a073a341403132a0a94098409740a471537143717031) = box27686_24_gram1640_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a390a38793b193ba83a9739873a273537132a09740b3a8b39887a375a381a390a3a983a9739873a2739173a073a341403132a0a94098409740a471537143717031 box27686_24_gram1640_run0_eq (box27686_24_gram1640_run32_eq)

def box27686_24_gram1640 : Tree 12 := .close 57 0x52b6b5735273b792b56292a032a09740b7a8b2a8b26575a392a3b573a27382735273ba81b781537132a0b7a8b398b19875a390a38793b193ba83a9739873a273537132a09740b3a8b39887a375a381a390a3a983a9739873a2739173a073a341403132a0a94098409740a471537143717031
private theorem box27686_24_gram1640_checked : box27686_24_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1639_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1640_run (by decide +kernel)

private def box27686_24_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1639_right.bind (run row27686Orientation.signs 32 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873a2738273ba8197409140b3a8b39875a3b1939873914387a15371a3414031a9409740b3a843a787a375a381a390a3a973a34140313270a940974043a7a4717031))).map Grid.toRows)
private def box27686_24_gram1641_run0 : Option (Grid 12) := box27686_24_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1641_run0_eq : (box27686_24_gram1639_right.bind (run row27686Orientation.signs 32 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873a2738273ba8197409140b3a8b39875a3b1939873914387a15371a3414031a9409740b3a843a787a375a381a390a3a973a34140313270a940974043a7a4717031)) = box27686_24_gram1641_run0 := by decide +kernel

private def box27686_24_gram1641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1641_run0.bind (run row27686Orientation.signs 24 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873))).map Grid.toRows)
private def box27686_24_gram1641_run32 : Option (Grid 12) := box27686_24_gram1641_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1641_run32_eq : (box27686_24_gram1641_run0.bind (run row27686Orientation.signs 24 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873)) = box27686_24_gram1641_run32 := by decide +kernel

private theorem box27686_24_gram1641_run : box27686_24_gram1639_right.bind (run row27686Orientation.signs 56 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873a2738273ba8197409140b3a8b39875a3b1939873914387a15371a3414031a9409740b3a843a787a375a381a390a3a973a34140313270a940974043a7a4717031) = box27686_24_gram1641_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873a2738273ba8197409140b3a8b39875a3b1939873914387a15371a3414031a9409740b3a843a787a375a381a390a3a973a34140313270a940974043a7a4717031 box27686_24_gram1641_run0_eq (box27686_24_gram1641_run32_eq)

def box27686_24_gram1641 : Tree 12 := .close 56 0x43b9b485b3758573b562b2a852b6b265b5735273ba81b781857184715471b7a8b2a8b398b198ba938493b193a9739873a2738273ba8197409140b3a8b39875a3b1939873914387a15371a3414031a9409740b3a843a787a375a381a390a3a973a34140313270a940974043a7a4717031
private theorem box27686_24_gram1641_checked : box27686_24_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1639_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1641_run (by decide +kernel)

def box27686_24_gram1639 : Tree 12 := .split 6 0xa273403132a043a787a3a273 1 7 (-106133392324147) box27686_24_gram1640 box27686_24_gram1641
private theorem box27686_24_gram1639_checked : box27686_24_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1638_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1639_run box27686_24_gram1639_left_eq box27686_24_gram1639_right_eq box27686_24_gram1640_checked box27686_24_gram1641_checked

private def box27686_24_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1638_right.bind (run row27686Orientation.signs 17 0x4031a273a34132a0b3a843a787a375a3a273a34132a0a27332a0984043a78493a273))).map Grid.toRows)
private def box27686_24_gram1642_run0 : Option (Grid 12) := box27686_24_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1642_run0_eq : (box27686_24_gram1638_right.bind (run row27686Orientation.signs 17 0x4031a273a34132a0b3a843a787a375a3a273a34132a0a27332a0984043a78493a273)) = box27686_24_gram1642_run0 := by decide +kernel

private theorem box27686_24_gram1642_run : box27686_24_gram1638_right.bind (run row27686Orientation.signs 17 0x4031a273a34132a0b3a843a787a375a3a273a34132a0a27332a0984043a78493a273) = box27686_24_gram1642_run0 :=
  box27686_24_gram1642_run0_eq

private def box27686_24_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1642_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram1642_left : Option (Grid 12) := box27686_24_gram1642_leftRows.map Grid.ofRows
private theorem box27686_24_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1642_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram1642_left := by decide +kernel

private def box27686_24_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1642_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram1642_right : Option (Grid 12) := box27686_24_gram1642_rightRows.map Grid.ofRows
private theorem box27686_24_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1642_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram1642_right := by decide +kernel

private def box27686_24_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1642_left.bind (run row27686Orientation.signs 32 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475a17575a32173a073a65376536352547153717351a0517051a34154317031503140314375a17575a3a27352736372a471547163715371437132717351753132a0))).map Grid.toRows)
private def box27686_24_gram1643_run0 : Option (Grid 12) := box27686_24_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1643_run0_eq : (box27686_24_gram1642_left.bind (run row27686Orientation.signs 32 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475a17575a32173a073a65376536352547153717351a0517051a34154317031503140314375a17575a3a27352736372a471547163715371437132717351753132a0)) = box27686_24_gram1643_run0 := by decide +kernel

private def box27686_24_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1643_run0.bind (run row27686Orientation.signs 22 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475))).map Grid.toRows)
private def box27686_24_gram1643_run32 : Option (Grid 12) := box27686_24_gram1643_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1643_run32_eq : (box27686_24_gram1643_run0.bind (run row27686Orientation.signs 22 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475)) = box27686_24_gram1643_run32 := by decide +kernel

private theorem box27686_24_gram1643_run : box27686_24_gram1642_left.bind (run row27686Orientation.signs 54 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475a17575a32173a073a65376536352547153717351a0517051a34154317031503140314375a17575a3a27352736372a471547163715371437132717351753132a0) = box27686_24_gram1643_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475a17575a32173a073a65376536352547153717351a0517051a34154317031503140314375a17575a3a27352736372a471547163715371437132717351753132a0 box27686_24_gram1643_run0_eq (box27686_24_gram1643_run32_eq)

def box27686_24_gram1643 : Tree 12 := .close 54 0x52969675975475a392a396739573a273527353717351a3415431762132a0a9409740954043a761a5a675a475a17575a32173a073a65376536352547153717351a0517051a34154317031503140314375a17575a3a27352736372a471547163715371437132717351753132a0
private theorem box27686_24_gram1643_checked : box27686_24_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1642_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1643_run (by decide +kernel)

private def box27686_24_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1642_right.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a26372ba815371a341403132a0a9409740b3a8b39843a7a67587a375a390a3b193a9739873a273a07391435371a341403132a0a940974043a7a073a47163717031))).map Grid.toRows)
private def box27686_24_gram1644_run0 : Option (Grid 12) := box27686_24_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1644_run0_eq : (box27686_24_gram1642_right.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a26372ba815371a341403132a0a9409740b3a8b39843a7a67587a375a390a3b193a9739873a273a07391435371a341403132a0a940974043a7a073a47163717031)) = box27686_24_gram1644_run0 := by decide +kernel

private def box27686_24_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1644_run0.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a2))).map Grid.toRows)
private def box27686_24_gram1644_run32 : Option (Grid 12) := box27686_24_gram1644_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1644_run32_eq : (box27686_24_gram1644_run0.bind (run row27686Orientation.signs 32 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a2)) = box27686_24_gram1644_run32 := by decide +kernel

private def box27686_24_gram1644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1644_run32.bind (run row27686Orientation.signs 28 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a2738273))).map Grid.toRows)
private def box27686_24_gram1644_run64 : Option (Grid 12) := box27686_24_gram1644_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1644_run64_eq : (box27686_24_gram1644_run32.bind (run row27686Orientation.signs 28 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a2738273)) = box27686_24_gram1644_run64 := by decide +kernel

private theorem box27686_24_gram1644_run : box27686_24_gram1642_right.bind (run row27686Orientation.signs 92 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a26372ba815371a341403132a0a9409740b3a8b39843a7a67587a375a390a3b193a9739873a273a07391435371a341403132a0a940974043a7a073a47163717031) = box27686_24_gram1644_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a26372ba815371a341403132a0a9409740b3a8b39843a7a67587a375a390a3b193a9739873a273a07391435371a341403132a0a940974043a7a073a47163717031 box27686_24_gram1644_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a2 box27686_24_gram1644_run32_eq (box27686_24_gram1644_run64_eq))

def box27686_24_gram1644 : Tree 12 := .close 92 0xb265b2735273b753b792b562b26132a0b2a8b1a8b398b198b59795b652b661a5a675b375b26596a375a392a3a9739873b5739573a273827352732173a653914396726352ba81b781537132a0a9409740b7a8b2a8b398b19843a787a375a392a352a381a390a3ba93b193a9739873a27382735273914376a26372ba815371a341403132a0a9409740b3a8b39843a7a67587a375a390a3b193a9739873a273a07391435371a341403132a0a940974043a7a073a47163717031
private theorem box27686_24_gram1644_checked : box27686_24_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1642_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1644_run (by decide +kernel)

def box27686_24_gram1642 : Tree 12 := .split 17 0x4031a273a34132a0b3a843a787a375a3a273a34132a0a27332a0984043a78493a273 1 7 (-106133392324147) box27686_24_gram1643 box27686_24_gram1644
private theorem box27686_24_gram1642_checked : box27686_24_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1638_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1642_run box27686_24_gram1642_left_eq box27686_24_gram1642_right_eq box27686_24_gram1643_checked box27686_24_gram1644_checked

def box27686_24_gram1638 : Tree 12 := .split 21 0x984080a38493a03140318471a3419840923084a743a787a381a380a387a182a180a1a471a051a0313270 3 7 (31084252076401) box27686_24_gram1639 box27686_24_gram1642
private theorem box27686_24_gram1638_checked : box27686_24_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1637_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1638_run box27686_24_gram1638_left_eq box27686_24_gram1638_right_eq box27686_24_gram1639_checked box27686_24_gram1642_checked

private def box27686_24_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1637_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram1645_run0 : Option (Grid 12) := box27686_24_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1645_run0_eq : (box27686_24_gram1637_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram1645_run0 := by decide +kernel

private theorem box27686_24_gram1645_run : box27686_24_gram1637_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram1645_run0 :=
  box27686_24_gram1645_run0_eq

def box27686_24_gram1645 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram1645_checked : box27686_24_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1637_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1645_run (by decide +kernel)

def box27686_24_gram1637 : Tree 12 := .split 7 0x50739741954175a3917354717031 1 10 (180754920877867) box27686_24_gram1638 box27686_24_gram1645
private theorem box27686_24_gram1637_checked : box27686_24_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1636_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1637_run box27686_24_gram1637_left_eq box27686_24_gram1637_right_eq box27686_24_gram1638_checked box27686_24_gram1645_checked

private def box27686_24_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1636_right.bind (run row27686Orientation.signs 10 0x5041928382a154714031327043a775a3a4717031))).map Grid.toRows)
private def box27686_24_gram1646_run0 : Option (Grid 12) := box27686_24_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1646_run0_eq : (box27686_24_gram1636_right.bind (run row27686Orientation.signs 10 0x5041928382a154714031327043a775a3a4717031)) = box27686_24_gram1646_run0 := by decide +kernel

private theorem box27686_24_gram1646_run : box27686_24_gram1636_right.bind (run row27686Orientation.signs 10 0x5041928382a154714031327043a775a3a4717031) = box27686_24_gram1646_run0 :=
  box27686_24_gram1646_run0_eq

private def box27686_24_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1646_run0 0 0 1 10 (176947078311965) false).map Grid.toRows)
private def box27686_24_gram1646_left : Option (Grid 12) := box27686_24_gram1646_leftRows.map Grid.ofRows
private theorem box27686_24_gram1646_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1646_run0 0 0 1 10 (176947078311965) false = box27686_24_gram1646_left := by decide +kernel

private def box27686_24_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1646_run0 0 0 1 10 (176947078311965) true).map Grid.toRows)
private def box27686_24_gram1646_right : Option (Grid 12) := box27686_24_gram1646_rightRows.map Grid.ofRows
private theorem box27686_24_gram1646_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1646_run0 0 0 1 10 (176947078311965) true = box27686_24_gram1646_right := by decide +kernel

private def box27686_24_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1646_left.bind (run row27686Orientation.signs 17 0xa341a0314031a94084a743a787a375a3a341a031403143a7a273a34143a7a471a051))).map Grid.toRows)
private def box27686_24_gram1647_run0 : Option (Grid 12) := box27686_24_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1647_run0_eq : (box27686_24_gram1646_left.bind (run row27686Orientation.signs 17 0xa341a0314031a94084a743a787a375a3a341a031403143a7a273a34143a7a471a051)) = box27686_24_gram1647_run0 := by decide +kernel

private theorem box27686_24_gram1647_run : box27686_24_gram1646_left.bind (run row27686Orientation.signs 17 0xa341a0314031a94084a743a787a375a3a341a031403143a7a273a34143a7a471a051) = box27686_24_gram1647_run0 :=
  box27686_24_gram1647_run0_eq

private def box27686_24_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1647_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram1647_left : Option (Grid 12) := box27686_24_gram1647_leftRows.map Grid.ofRows
private theorem box27686_24_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1647_run0 0 0 3 7 (31084252076401) false = box27686_24_gram1647_left := by decide +kernel

private def box27686_24_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1647_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram1647_right : Option (Grid 12) := box27686_24_gram1647_rightRows.map Grid.ofRows
private theorem box27686_24_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1647_run0 0 0 3 7 (31084252076401) true = box27686_24_gram1647_right := by decide +kernel

private def box27686_24_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1647_left.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a0317031403132a0a9409140b3a843a775a381a371a390a3a973a273a073a4715371a341a4317031403132a0a940974043a797a375a371a390a370a3a273a0735371703132a0))).map Grid.toRows)
private def box27686_24_gram1648_run0 : Option (Grid 12) := box27686_24_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1648_run0_eq : (box27686_24_gram1647_left.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a0317031403132a0a9409140b3a843a775a381a371a390a3a973a273a073a4715371a341a4317031403132a0a940974043a797a375a371a390a370a3a273a0735371703132a0)) = box27686_24_gram1648_run0 := by decide +kernel

private def box27686_24_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1648_run0.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a03170314031))).map Grid.toRows)
private def box27686_24_gram1648_run32 : Option (Grid 12) := box27686_24_gram1648_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1648_run32_eq : (box27686_24_gram1648_run0.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a03170314031)) = box27686_24_gram1648_run32 := by decide +kernel

private def box27686_24_gram1648_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1648_run32.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a03170314031))).map Grid.toRows)
private def box27686_24_gram1648_run64 : Option (Grid 12) := box27686_24_gram1648_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1648_run64_eq : (box27686_24_gram1648_run32.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a03170314031)) = box27686_24_gram1648_run64 := by decide +kernel

private def box27686_24_gram1648_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1648_run64.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a3))).map Grid.toRows)
private def box27686_24_gram1648_run96 : Option (Grid 12) := box27686_24_gram1648_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1648_run96_eq : (box27686_24_gram1648_run64.bind (run row27686Orientation.signs 32 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a3)) = box27686_24_gram1648_run96 := by decide +kernel

private def box27686_24_gram1648_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1648_run96.bind (run row27686Orientation.signs 3 0x218661a52165))).map Grid.toRows)
private def box27686_24_gram1648_run128 : Option (Grid 12) := box27686_24_gram1648_run128Rows.map Grid.ofRows
private theorem box27686_24_gram1648_run128_eq : (box27686_24_gram1648_run96.bind (run row27686Orientation.signs 3 0x218661a52165)) = box27686_24_gram1648_run128 := by decide +kernel

private theorem box27686_24_gram1648_run : box27686_24_gram1647_left.bind (run row27686Orientation.signs 131 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a0317031403132a0a9409140b3a843a775a381a371a390a3a973a273a073a4715371a341a4317031403132a0a940974043a797a375a371a390a370a3a273a0735371703132a0) = box27686_24_gram1648_run128 :=
  run_from_eq row27686Orientation.signs 32 99 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a0317031403132a0a9409140b3a843a775a381a371a390a3a973a273a073a4715371a341a4317031403132a0a940974043a797a375a371a390a370a3a273a0735371703132a0 box27686_24_gram1648_run0_eq (run_from_eq row27686Orientation.signs 32 67 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a03170314031 box27686_24_gram1648_run32_eq (run_from_eq row27686Orientation.signs 32 35 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a03170314031 box27686_24_gram1648_run64_eq (run_from_eq row27686Orientation.signs 32 3 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a3 box27686_24_gram1648_run96_eq (box27686_24_gram1648_run128_eq))))

def box27686_24_gram1648 : Tree 12 := .close 131 0x218661a521658273618286b1a621862132a086b9b19861a5b17581a3b5739143b562b162b7819671a341a621984097409140b7a8b2a884a743a761a5a675b26597a387a375a352a381a371a321a390a380a370a3ba93b193b573a273827352732173a0738073a653914376929672635287a182a1b781a47184715371a341a431a0317031403192a032a0a94097409140b7a8b3a843a797a387a375a392a381a371a390a370a3ba93b193a27352732173a0739143637287a1a4715371a341a431a0317031403132a0a9409140b3a843a775a381a371a390a3a973a273a073a4715371a341a4317031403132a0a940974043a797a375a371a390a370a3a273a0735371703132a0
private theorem box27686_24_gram1648_checked : box27686_24_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1647_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1648_run (by decide +kernel)

private def box27686_24_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1647_right.bind (run row27686Orientation.signs 32 0xa273ba8132a0b193a27332a0a9409140b3a875a381a390a3a2739143a341a031403132a0a94043a787a390a3a2735371a341a031403132a0a94043a775a390a35371a341403143a7))).map Grid.toRows)
private def box27686_24_gram1649_run0 : Option (Grid 12) := box27686_24_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1649_run0_eq : (box27686_24_gram1647_right.bind (run row27686Orientation.signs 32 0xa273ba8132a0b193a27332a0a9409140b3a875a381a390a3a2739143a341a031403132a0a94043a787a390a3a2735371a341a031403132a0a94043a775a390a35371a341403143a7)) = box27686_24_gram1649_run0 := by decide +kernel

private def box27686_24_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1649_run0.bind (run row27686Orientation.signs 4 0xa273ba8132a0b193))).map Grid.toRows)
private def box27686_24_gram1649_run32 : Option (Grid 12) := box27686_24_gram1649_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1649_run32_eq : (box27686_24_gram1649_run0.bind (run row27686Orientation.signs 4 0xa273ba8132a0b193)) = box27686_24_gram1649_run32 := by decide +kernel

private theorem box27686_24_gram1649_run : box27686_24_gram1647_right.bind (run row27686Orientation.signs 36 0xa273ba8132a0b193a27332a0a9409140b3a875a381a390a3a2739143a341a031403132a0a94043a787a390a3a2735371a341a031403132a0a94043a775a390a35371a341403143a7) = box27686_24_gram1649_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa273ba8132a0b193a27332a0a9409140b3a875a381a390a3a2739143a341a031403132a0a94043a787a390a3a2735371a341a031403132a0a94043a775a390a35371a341403143a7 box27686_24_gram1649_run0_eq (box27686_24_gram1649_run32_eq)

private def box27686_24_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1649_run32 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1649_left : Option (Grid 12) := box27686_24_gram1649_leftRows.map Grid.ofRows
private theorem box27686_24_gram1649_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1649_run32 0 0 1 7 (-83406183512807) false = box27686_24_gram1649_left := by decide +kernel

private def box27686_24_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1649_run32 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1649_right : Option (Grid 12) := box27686_24_gram1649_rightRows.map Grid.ofRows
private theorem box27686_24_gram1649_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1649_run32 0 0 1 7 (-83406183512807) true = box27686_24_gram1649_right := by decide +kernel

private def box27686_24_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1649_left.bind (run row27686Orientation.signs 32 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140b3a884939873a2738273527321738073637287a184715371a341a031403132a0974043a797a387a375a381a390a380a35371a341a940984043a78073a4717031))).map Grid.toRows)
private def box27686_24_gram1650_run0 : Option (Grid 12) := box27686_24_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1650_run0_eq : (box27686_24_gram1649_left.bind (run row27686Orientation.signs 32 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140b3a884939873a2738273527321738073637287a184715371a341a031403132a0974043a797a387a375a381a390a380a35371a341a940984043a78073a4717031)) = box27686_24_gram1650_run0 := by decide +kernel

private def box27686_24_gram1650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1650_run0.bind (run row27686Orientation.signs 32 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140))).map Grid.toRows)
private def box27686_24_gram1650_run32 : Option (Grid 12) := box27686_24_gram1650_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1650_run32_eq : (box27686_24_gram1650_run0.bind (run row27686Orientation.signs 32 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140)) = box27686_24_gram1650_run32 := by decide +kernel

private def box27686_24_gram1650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1650_run32.bind (run row27686Orientation.signs 9 0x52b6b571b7a8b2a8b198b175a27382735273))).map Grid.toRows)
private def box27686_24_gram1650_run64 : Option (Grid 12) := box27686_24_gram1650_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1650_run64_eq : (box27686_24_gram1650_run32.bind (run row27686Orientation.signs 9 0x52b6b571b7a8b2a8b198b175a27382735273)) = box27686_24_gram1650_run64 := by decide +kernel

private theorem box27686_24_gram1650_run : box27686_24_gram1649_left.bind (run row27686Orientation.signs 73 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140b3a884939873a2738273527321738073637287a184715371a341a031403132a0974043a797a387a375a381a390a380a35371a341a940984043a78073a4717031) = box27686_24_gram1650_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140b3a884939873a2738273527321738073637287a184715371a341a031403132a0974043a797a387a375a381a390a380a35371a341a940984043a78073a4717031 box27686_24_gram1650_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140 box27686_24_gram1650_run32_eq (box27686_24_gram1650_run64_eq))

def box27686_24_gram1650 : Tree 12 := .close 73 0x52b6b571b7a8b2a8b198b175a273827352739143b162ba81b781b57132a09840b7a8b2a8b1a8b19843a761a5a67587a375a381a390a380a3ba93b193a973a273a65391436352a03132a0a940984097409140b3a884939873a2738273527321738073637287a184715371a341a031403132a0974043a797a387a375a381a390a380a35371a341a940984043a78073a4717031
private theorem box27686_24_gram1650_checked : box27686_24_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1649_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1650_run (by decide +kernel)

private def box27686_24_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1649_right.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a375a392a381a390a380a3a2735273a073b7815371a341403132a0a940b7a884a743a775a390a3b193a0738073914376a2637287a1a47184716371537143717031))).map Grid.toRows)
private def box27686_24_gram1651_run0 : Option (Grid 12) := box27686_24_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1651_run0_eq : (box27686_24_gram1649_right.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a375a392a381a390a380a3a2735273a073b7815371a341403132a0a940b7a884a743a775a390a3b193a0738073914376a2637287a1a47184716371537143717031)) = box27686_24_gram1651_run0 := by decide +kernel

private def box27686_24_gram1651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1651_run0.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a3))).map Grid.toRows)
private def box27686_24_gram1651_run32 : Option (Grid 12) := box27686_24_gram1651_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1651_run32_eq : (box27686_24_gram1651_run0.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a3)) = box27686_24_gram1651_run32 := by decide +kernel

private def box27686_24_gram1651_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1651_run32.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3))).map Grid.toRows)
private def box27686_24_gram1651_run64 : Option (Grid 12) := box27686_24_gram1651_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1651_run64_eq : (box27686_24_gram1651_run32.bind (run row27686Orientation.signs 32 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3)) = box27686_24_gram1651_run64 := by decide +kernel

private def box27686_24_gram1651_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1651_run64.bind (run row27686Orientation.signs 6 0x862186b996b861b8b19898b6))).map Grid.toRows)
private def box27686_24_gram1651_run96 : Option (Grid 12) := box27686_24_gram1651_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1651_run96_eq : (box27686_24_gram1651_run64.bind (run row27686Orientation.signs 6 0x862186b996b861b8b19898b6)) = box27686_24_gram1651_run96 := by decide +kernel

private theorem box27686_24_gram1651_run : box27686_24_gram1649_right.bind (run row27686Orientation.signs 102 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a375a392a381a390a380a3a2735273a073b7815371a341403132a0a940b7a884a743a775a390a3b193a0738073914376a2637287a1a47184716371537143717031) = box27686_24_gram1651_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a375a392a381a390a380a3a2735273a073b7815371a341403132a0a940b7a884a743a775a390a3b193a0738073914376a2637287a1a47184716371537143717031 box27686_24_gram1651_run0_eq (run_from_eq row27686Orientation.signs 32 38 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a3 box27686_24_gram1651_run32_eq (run_from_eq row27686Orientation.signs 32 6 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3 box27686_24_gram1651_run64_eq (box27686_24_gram1651_run96_eq)))

def box27686_24_gram1651 : Tree 12 := .close 102 0x862186b996b861b8b19898b661a5a675b17575a381a321a3827321739143b7819671b571a341a6218621762132a098409740914086b9b7a843a7617597a387a396a375a381a321a390a380a3ba93b193a27382732173a0738073a653914370a276929672635287a184715371a341a031403192a032a0a94098409740914043a761a5a675b375b18497a387a375a392a381a390a380a3a2735273a073b7815371a341403132a0a940b7a884a743a775a390a3b193a0738073914376a2637287a1a47184716371537143717031
private theorem box27686_24_gram1651_checked : box27686_24_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1649_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1651_run (by decide +kernel)

def box27686_24_gram1649 : Tree 12 := .split 36 0xa273ba8132a0b193a27332a0a9409140b3a875a381a390a3a2739143a341a031403132a0a94043a787a390a3a2735371a341a031403132a0a94043a775a390a35371a341403143a7 1 7 (-83406183512807) box27686_24_gram1650 box27686_24_gram1651
private theorem box27686_24_gram1649_checked : box27686_24_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1647_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1649_run box27686_24_gram1649_left_eq box27686_24_gram1649_right_eq box27686_24_gram1650_checked box27686_24_gram1651_checked

def box27686_24_gram1647 : Tree 12 := .split 17 0xa341a0314031a94084a743a787a375a3a341a031403143a7a273a34143a7a471a051 3 7 (31084252076401) box27686_24_gram1648 box27686_24_gram1649
private theorem box27686_24_gram1647_checked : box27686_24_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1646_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1647_run box27686_24_gram1647_left_eq box27686_24_gram1647_right_eq box27686_24_gram1648_checked box27686_24_gram1649_checked

private def box27686_24_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1646_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram1652_run0 : Option (Grid 12) := box27686_24_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1652_run0_eq : (box27686_24_gram1646_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram1652_run0 := by decide +kernel

private theorem box27686_24_gram1652_run : box27686_24_gram1646_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram1652_run0 :=
  box27686_24_gram1652_run0_eq

def box27686_24_gram1652 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram1652_checked : box27686_24_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1646_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1652_run (by decide +kernel)

def box27686_24_gram1646 : Tree 12 := .split 10 0x5041928382a154714031327043a775a3a4717031 1 10 (176947078311965) box27686_24_gram1647 box27686_24_gram1652
private theorem box27686_24_gram1646_checked : box27686_24_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1636_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1646_run box27686_24_gram1646_left_eq box27686_24_gram1646_right_eq box27686_24_gram1647_checked box27686_24_gram1652_checked

def box27686_24_gram1636 : Tree 12 := .split 0 0x0 1 7 (-94769787918477) box27686_24_gram1637 box27686_24_gram1646
theorem box27686_24_gram1636_checked : box27686_24_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1635_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1636_run box27686_24_gram1636_left_eq box27686_24_gram1636_right_eq box27686_24_gram1637_checked box27686_24_gram1646_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
