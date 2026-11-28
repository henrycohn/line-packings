module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Ordered-face Gram exclusions for 10 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def case4757 : FaceCase 10 Order10.bounds tab10 where
  index := 4757
  code := ⟨"10 bcd,ade,afgh,aFijb,bjHf,ceDI,cIh,cgE,dFGj,die",10,0x10140284048400419004145,[0x4520405,0xcb4b8806,0x8c03,0x1c613,0x34aca15,0xaf428e16,0x448c24,0x3cd234,0x645444,0x39843,0x5c1a54,0x35e53,0x41663,0x4a063,0x2a273,0x46673,0xf6c2485,0x138b1c95]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 11, 16, 18, 2], 1⟩]
  tree := .box (.close 1 0x5120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4761 : FaceCase 10 Order10.bounds tab10 where
  index := 4761
  code := ⟨"10 bcd,ade,afgh,aFijb,bjHf,ceDg,cfIh,cgE,dGj,die",10,0x10140204048410419004145,[0x4520405,0xcb4b8806,0x8c03,0x1c613,0x34aca15,0xaf428e16,0x448c24,0x3cd234,0x31443,0x39843,0x2da53,0x35e53,0x835664,0x4a063,0x532274,0x46673,0xf6c2485,0x138b1c95]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 11, 16, 18, 2], 1⟩]
  tree := .box (.close 1 0x5120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4775 : FaceCase 10 Order10.bounds tab10 where
  index := 4775
  code := ⟨"10 bcd,ade,afgh,aGHib,bijf,ceg,cfjD,cDI,dHje,eig",10,0x11100814002412411004145,[0x4520405,0x19b38b8807,0x8c03,0x1c613,0x34aca15,0x15f0930e17,0x440c24,0x3c5234,0x31443,0x71d844,0x2da53,0x699e54,0x41e63,0x3a273,0x4a083,0x532484,0x9b5694,0x46693]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 13, 15, 16, 2], 1⟩]
  tree := .box (.close 1 0x6120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4802 : FaceCase 10 Order10.bounds tab10 where
  index := 4802
  code := ⟨"10 bcd,ade,afgh,aGib,bijf,ceg,cfjD,cIJ,dHje,eiHg",10,0x19100814000412411004145,[0x4520405,0xcd9b8806,0x8c03,0x1c613,0x34aca15,0xaf930e16,0x440c24,0x3c5234,0x31443,0xe89d845,0x2da53,0xd341e55,0x4a083,0x532484,0x9b5694,0x46693,0x4e2e3,0x424f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 13, 16, 2], 2⟩,
    .sector ⟨8, [2, 16, 18, 10], 2⟩,
    .sector ⟨16, [6, 15, 18, 8], 2⟩]
  tree := .box (.close 3 0x109390839063)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case4976 : FaceCase 10 Order10.bounds tab10 where
  index := 4976
  code := ⟨"10 bcd,ade,afgh,ahGib,bijf,cej,cjDI,cJd,dGe,eHgf",10,0x9500214001402411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x440c24,0x3c5234,0x649444,0x1d34c5846,0x5cda54,0x1b0449e56,0x41a63,0x6cdc64,0x7c9874,0x32273,0x2a483,0x4d693]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [12, 14, 0, 10], 1⟩,
    .sector ⟨6, [14, 13, 16, 2, 0], 1⟩]
  tree := .box (.close 1 0x7610)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5205 : FaceCase 10 Order10.bounds tab10 where
  index := 5205
  code := ⟨"10 bcd,ade,afgh,ahib,bHjf,cej,cjIh,cgEd,dJG,eIgf",10,0x21500204049400411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x10f6c0c26,0xf1639236,0x649444,0x39843,0x5cda54,0x35e53,0x109a5c65,0xf44a275,0x2a483,0x4d693,0x464c3,0x4e0d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 1⟩,
    .sector ⟨12, [4, 18, 17, 14], 2⟩,
    .sector ⟨12, [17, 14, 4, 18], 1⟩]
  tree := .box (.close 2 0x80737082)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5210 : FaceCase 10 Order10.bounds tab10 where
  index := 5210
  code := ⟨"10 bcd,ade,afgh,ahib,bHjf,cejg,cfIh,cgEd,dJG,eIf",10,0x20500204049410411004145,[0x4520405,0x338804,0x8c03,0x1c613,0x34aca15,0x2bce14,0x10f6c0c26,0xf1639236,0x31443,0x39843,0x2da53,0x35e53,0x109a5c65,0xf44a275,0x2a483,0x4d693,0x6464a4,0x9c1ab4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12, 14], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨10, [4, 8, 18, 12], 2⟩,
    .sector ⟨10, [8, 18, 12, 4], 2⟩,
    .sector ⟨12, [4, 10, 17, 14], 2⟩,
    .sector ⟨14, [4, 12, 9, 6], 2⟩,
    .sector ⟨18, [8, 17, 10], 1⟩]
  tree := .box (.close 2 0x84928460)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5792 : FaceCase 10 Order10.bounds tab10 where
  index := 5792
  code := ⟨"10 bcd,adef,aEFg,aheb,bdiC,bCj,cJih,dgi,ehgJ,fGI",10,0x22400510041000402464145,[0x1131928407,0x6730805,0x8c03,0x1c613,0xd73820a17,0x56bce15,0x20c23,0x515024,0x1d233,0x491634,0x64d644,0x549a54,0x441c64,0x7c5274,0x3a0c3,0x426c3,0x45ed3,0x4a2d3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [14, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 16, 5], 2⟩,
    .sector ⟨8, [2, 6, 16, 5], 3⟩,
    .sector ⟨12, [4, 19, 16, 14], 1⟩,
    .sector ⟨12, [4, 19, 16, 14], 2⟩,
    .sector ⟨12, [4, 19, 16, 14], 3⟩,
    .sector ⟨12, [19, 16, 14, 4], 2⟩]
  tree := .box (.close 4 0x9782728192718241)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case5988 : FaceCase 10 Order10.bounds tab10 where
  index := 5988
  code := ⟨"10 bcd,adef,aEg,aghib,biCj,bjH,cJhd,dgFi,dhe,eGf",10,0x2500414061001400424145,[0x11317a8407,0x330804,0x8c03,0x1c613,0xd6e820a17,0x2b4e14,0x440c24,0x549024,0x3c5234,0x4cd634,0x64d244,0x449a54,0x39863,0x41c63,0x35e73,0x3e273,0x7b64a4,0x9b1cb4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨2, [0, 6, 8, 10], 3⟩,
    .sector ⟨2, [6, 8, 10, 0], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨6, [16, 2, 0, 12, 14], 1⟩,
    .sector ⟨8, [2, 16, 5, 18], 3⟩,
    .sector ⟨8, [16, 5, 18, 2], 2⟩,
    .sector ⟨12, [4, 19, 14, 6], 1⟩,
    .sector ⟨12, [4, 19, 14, 6], 2⟩,
    .sector ⟨12, [19, 14, 6, 4], 1⟩,
    .sector ⟨12, [19, 14, 6, 4], 2⟩,
    .sector ⟨14, [6, 12, 11, 16], 2⟩,
    .sector ⟨14, [11, 16, 6, 12], 1⟩,
    .sector ⟨16, [6, 14, 8], 2⟩,
    .sector ⟨16, [14, 8, 6], 1⟩,
    .fan ⟨14,16,6,12⟩]
  tree := .box (.close 189 0x904292714271907140717041742174909270917041702170974072407140742071202174907420741074407270424071905174907480724071202174715480939183407270424071905174905490748098709840724071209386816521749074507470548593659380939183407254714071856190517490549074809870984072406598538793868165907450747054859365938093918340724071856190517490748098709840724065985497538793868165705485936593809391834072547140718561905174905490748098709840974065985387938681659074507470548593809391834072547140718561905174905490748098709840659893868165917490745074705485938093918340725471407185619051749054907480987098406598938690745074705454938093918340725471407185619051749074805480437098406597508793868593809391834072407185617490987098409740905174805087938690869176859397834072657140717480)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6244 : FaceCase 10 Order10.bounds tab10 where
  index := 6244
  code := ⟨"10 bcd,adef,aEgh,ahieb,bdCj,bjI,cJh,cgid,dhF,eGf",10,0x2500484041400400464145,[0x11278a8407,0x338804,0x8c03,0x1c613,0xd70320a17,0x2bce14,0x20c23,0x549024,0x1d233,0x4cd634,0x64d244,0x39843,0x449a54,0x35e53,0x41c63,0x3e273,0x117b64a5,0x1363a0b5]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 3⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 1⟩,
    .sector ⟨6, [16, 8, 2, 0, 14], 2⟩,
    .sector ⟨8, [2, 6, 5, 18], 2⟩,
    .sector ⟨8, [6, 5, 18, 2], 1⟩,
    .sector ⟨8, [6, 5, 18, 2], 2⟩,
    .sector ⟨8, [5, 18, 2, 6], 1⟩,
    .sector ⟨10, [2, 18, 17], 1⟩,
    .sector ⟨10, [18, 17, 2], 1⟩,
    .sector ⟨14, [4, 12, 16, 6], 2⟩,
    .sector ⟨14, [4, 12, 16, 6], 3⟩,
    .sector ⟨14, [12, 16, 6, 4], 2⟩]
  tree := .box (.close 4 0x9362928121809840)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6288 : FaceCase 10 Order10.bounds tab10 where
  index := 6288
  code := ⟨"10 bcd,adef,aEgh,ahijb,bjCG,bGIJ,cEF,cid,dhFj,diFe",10,0x10940484001428400424145,[0x899a8406,0x338804,0x8c03,0x1c613,0x6b920a16,0x2bce14,0x448c24,0x535024,0x3cd234,0x4b1634,0x31243,0xe82d845,0x21a53,0xd545e55,0x41c63,0x4a063,0x3e273,0x46673,0x4e2a3,0x424b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [2, 13, 17, 19], 3⟩]
  tree := .box (.close 1 0x9120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case6317 : FaceCase 10 Order10.bounds tab10 where
  index := 6317
  code := ⟨"10 bcd,adef,aEgh,aieb,bdjC,bGJ,cFh,cgji,dhj,eihF",10,0x14900404040420400464145,[0x899a8406,0x6838805,0x8c03,0x1c613,0x6b920a16,0x57c4e15,0x20c23,0xa695025,0x1d233,0x9231635,0x39843,0x35e53,0x44a064,0x8cd274,0x9bdaa4,0x63a4b4,0x424e3,0x4e2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨4, [0, 9, 12, 14], 2⟩,
    .sector ⟨6, [0, 16, 8, 2], 1⟩,
    .sector ⟨6, [16, 8, 2, 0], 2⟩,
    .sector ⟨8, [2, 6, 18, 5], 3⟩,
    .sector ⟨12, [4, 11, 14], 1⟩,
    .sector ⟨14, [4, 12, 18, 16], 3⟩,
    .sector ⟨14, [12, 18, 16, 4], 2⟩,
    .sector ⟨18, [8, 16, 14, 11], 1⟩,
    .sector ⟨18, [8, 16, 14, 11], 3⟩,
    .sector ⟨18, [16, 14, 11, 8], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 4 0x8251824152418460)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
