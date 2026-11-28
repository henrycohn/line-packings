module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Box06

/-! # Ordered-face row 22714

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree22714 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (box22714_0) (box22714_1)) (.split (208221114021707) (.split (207482242207841) (box22714_2) (box22714_3)) (.split (208959985835573) (box22714_4) (.split (209329421742506) (box22714_5) (box22714_6))))

theorem tree22714_checked : tree22714.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22714_0_checked box22714_1_checked) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box22714_2_checked box22714_3_checked) (CoherenceTree.withAngles_split_of box22714_4_checked (CoherenceTree.withAngles_split_of box22714_5_checked box22714_6_checked))))

def case22714 : FaceCase 12 Order12.bounds tab12 where
  index := 22714
  code := ⟨"12 bcd,adef,afgh,aijb,bjHk,bkgc,cfIJ,cEl,dlG,dGe,eLf,hKi",12,0x850000014002140204008410401404145,[0x228404,0xd0b38806,0x8c03,0x1c613,0x1aca14,0xafbc4e16,0x448c24,0x551024,0x3cd234,0x4d5634,0x31443,0xe4cd845,0x2da53,0xd921e55,0x936064,0x8b2674,0xa5de84,0x75aa94,0xc8de8a5,0x15b41ab5]⟩
  orientation := row22714Orientation
  cuts := row22714Cuts
  tree := tree22714
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree22714_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
