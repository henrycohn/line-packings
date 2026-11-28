module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order10.Bank
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Ordered-face Gram exclusions for 10 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order10Faces
open Census Census.PackedDisk RankThreeGram

def case1723 : FaceCase 10 Order10.bounds tab10 where
  index := 1723
  code := ⟨"10 bcd,ade,afEg,aghb,bhCi,cjH,cIJd,dJFe,eGj,fiGH",10,0x1a400210025001401024145,[0x1152820407,0x330804,0x8c03,0x1c613,0xd319aca17,0x2b4e14,0x438c24,0x3bd234,0x645244,0x4bd444,0x5b9054,0x441a54,0x74d864,0x6c9e74,0x3e4a3,0x4dcb3,0x4e2c3,0x424d3]⟩
  orientation := .signed 0x9c5910000009410100000000000000000000000000007c94f00000000000000000000000000000000000000000000000000000000000000000000000122a410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ea22800000000000000004897a80000000000000000000000000000000000000000000000000000000000000000000000000000162489000000000004cc20800000000000000000000000000000000041141000000000000000000000000000111141404504000000000000000000000122041500204408010000003100244600c20801 [⟨0,2,0,2,4⟩,⟨0,6,2,8,0⟩,⟨0,11,8,16,0⟩,⟨0,17,16,18,0⟩,⟨0,14,18,10,0⟩,⟨0,9,10,4,0⟩,⟨0,1,4,0,2⟩,⟨6,12,6,14,2⟩,⟨6,10,14,8,2⟩,⟨11,5,5,13,1⟩,⟨17,13,13,18,7⟩,⟨9,7,15,9,3⟩,⟨9,8,9,4,10⟩,⟨12,16,12,19,6⟩,⟨12,15,19,14,6⟩,⟨10,4,11,5,1⟩,⟨5,3,1,7,3⟩]
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨2, [0, 6, 8], 2⟩,
    .sector ⟨4, [0, 10, 9, 12], 1⟩,
    .sector ⟨4, [0, 10, 9, 12], 2⟩,
    .sector ⟨4, [10, 9, 12, 0], 2⟩,
    .sector ⟨4, [9, 12, 0, 10], 1⟩,
    .sector ⟨6, [0, 12, 14, 2], 2⟩,
    .sector ⟨8, [2, 14, 5, 16], 2⟩,
    .sector ⟨12, [4, 17, 19, 6], 2⟩,
    .sector ⟨14, [6, 19, 11, 8], 2⟩,
    .sector ⟨14, [19, 11, 8, 6], 2⟩,
    .sector ⟨18, [10, 16, 13, 15], 2⟩]
  tree := .split (188045128428576) (.box (.close 1 0x4210)) (.box (.close 20 0x42104063645360434352405254214370516354726142704260425120649872955063603243103210))
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2010 : FaceCase 10 Order10.bounds tab10 where
  index := 2010
  code := ⟨"10 bcd,ade,afg,aFhb,bhGf,ceDij,cjE,dIe,fHj,fig",10,0x11400840005008419004145,[0x4520405,0xcb4b0806,0x8c03,0x1c613,0x34aca15,0xad428e16,0x438c24,0x3bd234,0x649444,0x5cda54,0x745664,0x541e74,0xd9c5c85,0xf849895,0x4a0a3,0x466b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨10, [4, 8, 7, 16, 18], 1⟩,
    .sector ⟨12, [4, 18, 9], 2⟩]
  tree := .box (.close 1 0x4210)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2117 : FaceCase 10 Order10.bounds tab10 where
  index := 2117
  code := ⟨"10 bcd,ade,afg,aFhib,biGf,ceDj,cjE,dJi,dhe,fHg",10,0x9400414001008419004145,[0x4520405,0xcb4b0806,0x8c03,0x1c613,0x34aca15,0xad428e16,0x440c24,0x3c5234,0x649444,0x5cda54,0x74d664,0x41c63,0x549e74,0x3e273,0xd9ba085,0x117c9895]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 11, 14, 16, 2], 1⟩]
  tree := .box (.close 1 0x5120)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2213 : FaceCase 10 Order10.bounds tab10 where
  index := 2213
  code := ⟨"10 bcd,ade,afg,agFhb,bhif,ceiD,cjd,dJe,eJf,gHI",10,0x29000050005001419004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x438c24,0x3bd234,0x19279d446,0x16674da56,0xb8c9865,0xd9c1475,0x84dc84,0x2a083,0x45693,0x7ca294]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 11, 14, 2, 0], 1⟩]
  tree := .box (.close 1 0x6510)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2218 : FaceCase 10 Order10.bounds tab10 where
  index := 2218
  code := ⟨"10 bcd,ade,afg,agFhb,bhif,cejD,cJd,die,ehj,fiG",10,0x12400410005001419004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x438c24,0x3bd234,0x327179d447,0x2cce849a57,0x5cd864,0x6c9474,0x41c83,0x54a084,0x8cd694,0x3e293]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [10, 12, 0], 1⟩,
    .sector ⟨6, [12, 11, 14, 2, 0], 1⟩]
  tree := .box (.close 1 0x6510)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2679 : FaceCase 10 Order10.bounds tab10 where
  index := 2679
  code := ⟨"10 bcd,ade,afg,aghb,bif,ceiHj,cjId,dIFJ,eGHf,fHg",10,0x9400a50021001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x220d9b8c27,0x1df2645237,0x649444,0x5cda54,0x745864,0x6c1e74,0x2a083,0x45693,0x49ea3,0x3e0a3,0x45cb3,0x3a6b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 2], 2⟩,
    .sector ⟨10, [4, 8, 16, 15, 18], 3⟩,
    .sector ⟨16, [13, 15, 10, 8], 1⟩,
    .sector ⟨18, [15, 12, 10], 1⟩]
  tree := .box (.close 2 0x70636072)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2898 : FaceCase 10 Order10.bounds tab10 where
  index := 2898
  code := ⟨"10 bcd,ade,afg,aghib,bHf,ceHIj,cjhd,dgEFi,dhFJ,fIg",10,0x21400484069001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x21ed9c0c27,0x1e32639237,0x649444,0x5cda54,0x39863,0x41c63,0x35e73,0x3e273,0x29e83,0x39693,0x45ea3,0x4a2a3,0x3a0b3,0x426b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 2⟩,
    .sector ⟨10, [4, 8, 15, 17, 18], 3⟩]
  tree := .box (.close 1 0x8620)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2899 : FaceCase 10 Order10.bounds tab10 where
  index := 2899
  code := ⟨"10 bcd,ade,afg,aghib,bHf,ceHj,cjhd,dgEFi,dhJ,fIg",10,0x21400404069001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x21ed9c0c27,0x1e32639237,0x649444,0x5cda54,0x39863,0x41c63,0x35e73,0x3e273,0x29e83,0x39693,0x945ea4,0x7426b4]⟩
  orientation := .unsigned
  cuts := [.sector ⟨0, [2, 4, 6], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 2⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨6, [12, 14, 16, 2, 0], 3⟩,
    .sector ⟨6, [14, 16, 2, 0, 12], 2⟩,
    .sector ⟨10, [4, 8, 15, 18], 1⟩,
    .sector ⟨10, [4, 8, 15, 18], 2⟩,
    .sector ⟨10, [8, 15, 18, 4], 2⟩,
    .sector ⟨10, [15, 18, 4, 8], 1⟩,
    .sector ⟨12, [4, 18, 14, 6], 1⟩,
    .sector ⟨12, [18, 14, 6, 4], 1⟩,
    .sector ⟨14, [12, 9, 11, 16, 6], 1⟩,
    .sector ⟨14, [9, 11, 16, 6, 12], 2⟩]
  tree := .box (.close 8 0x90849472907292717261426140212170)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case2906 : FaceCase 10 Order10.bounds tab10 where
  index := 2906
  code := ⟨"10 bcd,ade,afg,aghib,bHf,ceIj,cjhd,dgEi,dhFJ,fIg",10,0x21400484049001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x21ed9c0c27,0x1e32639237,0x649444,0x5cda54,0x39863,0x41c63,0x35e73,0x3e273,0x545e84,0x741694,0x4a2a3,0x426b3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [0, 12, 14, 16, 2], 1⟩,
    .sector ⟨6, [0, 12, 14, 16, 2], 3⟩,
    .sector ⟨10, [4, 8, 17, 18], 2⟩,
    .fan ⟨14,16,6,12⟩]
  tree := .box (.close 1 0x8620)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3025 : FaceCase 10 Order10.bounds tab10 where
  index := 3025
  code := ⟨"10 bcd,ade,afg,aghib,biHf,ceH,cjd,djEF,dJe,gIh",10,0x25000014029001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32513bd447,0x2dc684da57,0x749864,0x6cde74,0x29e83,0x7ce084,0x39693,0x8c9c94]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨18, [17, 14, 12], 1⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3026 : FaceCase 10 Order10.bounds tab10 where
  index := 3026
  code := ⟨"10 bcd,ade,afg,aghib,biHf,ceH,cjhd,dgjEF,dJe,gIh",10,0x25000014069001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32513bd447,0x2dc684da57,0x39863,0x35e73,0x29e83,0x7ce084,0x39693,0x8c9c94,0x3a4c3,0x4ded3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨8, [16, 15, 10, 2], 1⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case3122 : FaceCase 10 Order10.bounds tab10 where
  index := 3122
  code := ⟨"10 bcd,ade,afg,aghib,bijHf,ceH,cJd,dJEF,dje,eiGH",10,0x1a100014029001411004145,[0x4520405,0x330804,0x8c03,0x1c613,0x34aca15,0x2b4e14,0x440c24,0x3c5234,0x32713bd447,0x2dc6849a57,0x74d864,0x6c9e74,0x29e83,0x4a083,0x3e483,0x39693,0x4dc93,0x46693]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0, 12], 1⟩,
    .sector ⟨8, [16, 18, 15, 10, 2], 2⟩]
  tree := .box (.close 1 0x8710)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order10Faces
